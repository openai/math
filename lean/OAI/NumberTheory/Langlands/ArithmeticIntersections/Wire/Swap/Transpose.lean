module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Table
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireAPI

/-!
# Comparison with the swap wire and passage to volumes
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep Table
open Filter Real

namespace Swap

variable {K α : Type} [Field K]

def atI (i : Cell α) : α :=
  if i.1 then i.2.1 else i.2.2

def atO (i : Cell α) : α ⊕ α :=
  if i.1 then Sum.inl i.2.2 else Sum.inr i.2.1

lemma flag {i j : Cell α} (h : atO i = atO j) : i.1 = j.1 := by
  rcases i with ⟨_|_,_⟩ <;> rcases j with ⟨_|_,_⟩ <;> simp [atO] at *

def code : Cell α ↪ (α × α) × α × (α ⊕ α) :=
  ⟨fun i => (i.2,atI i,atO i), by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (flag (Prod.mk.inj h₂).2) h₁⟩

lemma entry (i : Cell α) :
    (Tri.swapWire K α).entries (code i) = 1 := by
  rcases i with ⟨_|_,x,y⟩ <;> simp [Tri.swapWire, Tri.entries, code, atI, atO,
    Tri.cat, Tri.twoWire, Tri.reindex]

lemma zero_entry (i : (α × α) × α × (α ⊕ α)) (h : i ∉ Set.range code) :
    (Tri.swapWire K α).entries i = 0 := by
  rcases i with ⟨⟨x,y⟩,z,w|w⟩ <;>
    simp [Tri.entries, Tri.swapWire, Tri.cat, Tri.twoWire, Tri.reindex]
  · rintro rfl rfl; exact h ⟨(true,x,y), rfl⟩

  · rintro rfl rfl; exact h ⟨(false,x,y), rfl⟩

lemma score_zero (i : (α × α) × α × (α ⊕ α)) :
    (Tri.swapWire K α).scores i = 0 := by
  rcases i with ⟨_,_,_|_⟩ <;> rfl

def tape (α : Type) (J : ℝ) : Tape ℂ (Cell α) where
  fmt := (Tri.fmt J).pull code
  score _ := 0
  valid := .const _

lemma tape_eq (J x) (i j : Cell α) :
    (tape α J).fmt.eqAt x i j ↔
    (x = J → i.2=j.2) ∧ (x=Complex.I → atI i = atI j) ∧ (x=0 → atO i = atO j) := by
  simp [tape, Tri.fmt, code]

variable (p : Fare K) (α : Type) [Fintype α] [Nonempty α]

lemma cost_tape (J : ℝ) :
    p.cost (tape α J) = (Tri.swapWire K α).priced p.price J := by
  have e := p.sc.pad (t := fun _ => 1) code
    (show Pads (tape α J).fmt _ _ (Tri.swapWire K α).entries code from
      ⟨fun _ _ _ => Iff.rfl, entry, zero_entry⟩)
    (tape α J).valid ((Tri.swapWire K α).scores_local J)
    (fun i _ => (score_zero _).symm)
  rw [Tri.priced, ← e, ← p.coe_cost]
  rfl

lemma tagged (J : ℝ) :
    p.cost (table α (J:ℂ) dest rev) ≤ p.cost (tape α J) + log 2 := by
  have h := p.send (tape α J) (table α (J:ℂ) dest rev) 0 Complex.I Prod.fst
    (fun _ _ g => flag (((tape_eq ..).mp g).2.2 rfl))
  simp only [dist_zero_left, Complex.norm_I, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.cast_ofNat, one_mul] at h
  refine h ?_ (fun _ => by rw [table_score]; exact le_rfl)
  intro x i j
  rw [tape_eq, table_eq]
  rintro ⟨hh,hi,ho⟩ f
  refine ⟨hh, ?_, ?_⟩
  · rintro (_|_) e
    · have o := ho e
      refine ⟨flag o, fun s => ?_⟩
      simpa [atO, ← flag o, s] using o
    · refine ⟨f e, fun s => ?_⟩
      simpa [atI, ← f e, s] using hi e
  · rintro (_|_) e
    · refine ⟨f e, fun s => ?_⟩
      simpa [atI, ← f e, s] using hi e
    · have o := ho e
      refine ⟨flag o, fun s => ?_⟩
      simpa [atO, ← flag o, s] using o

lemma centered (J : ℝ) :
    (Tri.swapWire K α).centered p.price J =
      p.cost (tape α J) - J * logN (α × α) := by
  rw [Tri.centered, cost_tape, logN, Nat.card_eq_fintype_card]

lemma anti : Antitone ((Tri.swapWire K α).centered p.price) := by
  intro J L h
  have s := p.send (tape α J) (tape α L) J L Prod.snd
    (fun _ _ g => ((tape_eq ..).mp g).1 rfl)
    (fun _ _ _ g e => (tape_eq ..).mpr ⟨e, ((tape_eq ..).mp g).2⟩) (fun _ => le_rfl)
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)] at s
  rw [centered, centered, logN]
  linarith

lemma centered_lower (J : ℝ) :
    2 * p.ask α J - p.ask (α × α) J - log 2 ≤
      (Tri.swapWire K α).centered p.price J := by
  have d : J ≤ dist (J:ℂ) (Complex.I / 2) := by
    rw [dist_eq_norm]
    simpa using Complex.re_le_norm ((J:ℂ) - Complex.I / 2)
  have hlogs : logN (α×α) = 2 * logN α := by
    have ha : (0:ℝ) < Nat.card α := Nat.cast_pos.mpr Nat.card_pos
    rw [logN, logN, Nat.card_prod, Nat.cast_mul, log_mul ha.ne' ha.ne', two_mul]
  have hn : 0 ≤ logN α := log_nonneg (by exact_mod_cast Nat.card_pos (α := α))
  rw [centered,Fare.ask,Fare.ask,hlogs]
  linarith only [mul_le_mul_of_nonneg_right d hn, tagged p α J,
    interpolate α p (J:ℂ), unhook α p (J:ℂ)]

lemma vol_lower :
    2 * p.v α - p.v (α × α) - log 2 ≤
      (Tri.swapWire K α).vol p.price := by
  have hb : BddBelow (Set.range ((Tri.swapWire K α).centered p.price)) := by
    refine ⟨-p.ask (α×α) 0 - log 2, ?_⟩
    rintro _ ⟨J,rfl⟩
    refine le_trans ?_ (anti p α (le_max_right 0 J))
    have h := p.ask_anti (α×α) (le_max_left 0 J)
    linarith [centered_lower p α (max 0 J), p.ask_nonneg α (max 0 J)]
  have ht := tendsto_atTop_ciInf (anti p α) hb
  rw [Tri.vol, ht.limUnder_eq]
  exact le_of_tendsto_of_tendsto'
    ((((p.tendsto_ask α).const_mul 2).sub (p.tendsto_ask (α×α))).sub_const _)
    ht (centered_lower p α)

end Swap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
