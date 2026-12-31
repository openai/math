module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Frame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Token

/-! # Fees in finite displays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike Pad Poles Spec

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

/-- Demanded charges at a finite stage. -/
def chargeAt (h : V → ℝ) (n : ℕ) : Token P V → Local P n :=
  restrict n ∘ charge h

/-- Plain fees at a finite stage, before the pole upgrade. -/
def fee (h : V → ℝ) (n : ℕ) : Token P V → Plain (Axes n) :=
  unpack ∘ chargeAt h n

theorem doublet_snd (e : Bool ↪ ℕ) (q) : (doublet (P := P) e q).2 = 0 := by
  simp [doublet]

theorem doublet_fst (e : Bool ↪ ℕ) (q) (j : ℕ) :
    (doublet (P := P) e q).1 j = box (Function.extend e q 0 j) := by
  classical
  simp only [doublet, Prod.fst_sum, poi_fst, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    simp
  · rw [Function.extend_apply' q (0 : ℕ → ℝ × ℝ) j h]
    have he : ∀ i, e i ≠ j := fun i hi => h ⟨i,hi⟩
    simp [he]

theorem inkFee_fst (i : ℕ) (c w) :
    (inkFee (P := P) i c w).1 = Finsupp.single i (strip c) := by
  simp [inkFee, Finsupp.sum, Prod.fst_sum]

theorem inkFee_snd (i : ℕ) (c w) (q : ℕ × ℕ) :
    (inkFee (P := P) i c w).2 q = (if i = q.1 then w q.2 else 0, 0) := by
  rcases q with ⟨k,j⟩
  simp only [inkFee, Finsupp.sum, Prod.snd_add, poi_snd, zero_add, Prod.snd_sum, mark_snd,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  rcases eq_or_ne i k with rfl|hx
  · by_cases hw : w j = 0 <;> simp [hw]
    rfl
  · simp [hx]
    rfl

theorem cover_charge_exception (h : V → ℝ) (t : Token P V) (i : ℕ)
    (ht : ∀ p, t ≠ .move i p) :
    box (cover ((charge h t).1 i)) = (charge h t).1 i := by
  cases t
  case move j p =>
    have : j ≠ i := by rintro rfl; exact ht p rfl
    simp [charge, this]
  all_goals simp [charge, doublet_fst, inkFee_fst, Finsupp.single_apply, -map_add]
  all_goals split <;> simp [strip_eq, -map_add]

/-- Every demanded charge is a plain charge except active moves. -/
theorem fee_pack_or (h : V → ℝ) (n : ℕ) (t : Token P V) :
    pack P (fee h n t) = chargeAt h n t ∨ ∃ (i : Fin n) (p : P), t = .move i p := by
  refine or_iff_not_imp_right.mpr fun ht => Prod.ext (funext fun i => ?_) rfl
  exact cover_charge_exception h t i (fun p he => ht ⟨i,p,he⟩)

variable (h : V → ℝ) {n : ℕ}

/-- Fee of a token charged on a displayed arithmetic axis. -/
theorem fee_of_poi {t : Token P V} {i : Fin n} {p : P}
    (ht : charge h t = poi i p) :
    fee h n t = Pi.single (.inl i) (cover p) := by
  funext z
  rcases z with j | q
  · by_cases this : i = j
    · subst j; simp [fee, chargeAt, ht]
    · simp [fee, chargeAt, ht, Fin.val_inj, Ne.symm this]
  · simp [fee, chargeAt, ht]

theorem fee_of_zero {t : Token P V} (ht : charge h t = 0) :
    fee h n t = 0 := by
  funext z
  rcases z with j | q <;> simp [fee, chargeAt, ht]

theorem fee_move (i : Fin n) (p : P) :
    fee h n (.move i p) = Pi.single (.inl i) (cover (offset p)) :=
  fee_of_poi h rfl

theorem fee_marker (i j : Fin n) (r : ℝ) :
    fee (P := P) h n (.marker i j r) = Pi.single (M := fun _ : Axes n => ℝ × ℝ) (.inr (i,j)) (r,-r) := by
  funext z
  rcases z with k | ⟨k,l⟩
  · simp [fee, chargeAt, charge]
  · simp [fee, chargeAt, charge, Finsupp.single_apply, Pi.single_apply, Fin.val_inj, eq_comm]

theorem fee_ink_inl (i : ℕ) (l : Binomial.Letter) (k : Fin n) :
    fee (P := P) h n (.ink i l) (.inl k) =
      if i = k then (l.fee.1, 0) else 0 := by
  simp [fee, chargeAt, charge, inkFee_fst, Finsupp.single_apply]
  split <;> simp

theorem fee_ink_inr (i : ℕ) (l : Binomial.Letter) (q : Fin n × Fin n) :
    fee (P := P) h n (.ink i l) (.inr q) =
      (if i = q.1 then l.fee.2 q.2 else 0, 0) := by
  simp [fee, chargeAt, charge, inkFee_snd]

def up (e : Bool ↪ Fin n) : Bool ↪ ℕ := e.trans Fin.valEmbedding

def down (e : Bool ↪ ℕ) (he : ∀ i, e i < n) : Bool ↪ Fin n :=
  ⟨fun i => ⟨e i, he i⟩, fun _ _ hx => e.inj' (congrArg Fin.val hx)⟩

@[simp] theorem up_apply (e : Bool ↪ Fin n) (i : Bool) : up e i = e i := rfl

@[simp] theorem up_down (e : Bool ↪ ℕ) (he : ∀ i, e i < n) :
    up (down e he) = e := rfl

theorem fee_of_doublet {t : Token P V} {e : Bool ↪ Fin n} {q}
    (ht : charge h t = doublet (up e) q) :
    fee h n t = Sum.elim (Function.extend e q 0) 0 := by
  funext z
  rcases z with i | k
  · simp [fee, chargeAt, ht, doublet_fst]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [← up_apply]
      rw [(up e).injective.extend_apply, e.injective.extend_apply]
    · have hh : ∀ j, e j ≠ i := fun j hj => hi ⟨j,hj⟩
      simp [Function.extend, Fin.val_inj, hh]
  · simp [fee, chargeAt, ht, doublet_snd]
