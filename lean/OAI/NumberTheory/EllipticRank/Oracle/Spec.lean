module
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-- A fixed large alphabet. -/
structure Ticket where
  code : ShelfModel.Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

/-- Probability functional supported on P, all ordinary. -/
structure Supports (σ : Form) (P : World → Prop) : Prop where
  const (x : ℝ) : σ (fun _ => x) = x
  positive (f : Reader) (B : ℝ)
    (hb : ∀ w, |f w| ≤ B)
    (hp : ∀ w, P w → 0 ≤ f w) : 0 ≤ σ f

/-! ### Parameters

Separate constants for
* horizonH: the sparse horizon H. Testable indices are hyperfinite with
  size polynomial in H.
* `width`: ticket budget. Through exp((log H)^(17/16)).
* `precision`: exp(log log H / log log log log H).
* `ceiling`: exp(precision). Large box usable in multiplicative optimization.
-/

def width : ℝˢ := hexp (hexp ((17/16) * hlog (hlog horizonH)))

def precision : ℝˢ :=
  let l := hlog (hlog horizonH)
  max 2 (hexp (l / hlog (hlog l)))

def ceiling : ℝˢ := hexp precision

@[trop_unfold] def Low (G : Scale) := 1 ≺ₐ[G.v] precision
@[trop_unfold] def Thin (x : ℝˢ) := 1 ≺ₐ[x] ceiling

/-! ### Master oracle -/

abbrev Worlds := fixed World
abbrev Read := Worlds ⟶ᵢ ℝˢ
abbrev Menu := IPred Read

/-- Polynomial in the horizon. -/
@[trop_unfold] def Fits {α : Type u} (s : Hy (Finset α)) :=
  (★((s.card : ℝ)) : ℝˢ) ≼ₐ[horizonH] 1

/-- The evaluations in an optimization problem must be in this interval. -/
def Box (x : ℝˢ) := 1 < precision - x ∧ precision - x < ceiling

/-- `Wins x y`: x is better (= larger), up to tolerance. -/
def Wins (x y : ℝˢ) :=
  precision - x ≤ (1 + 1/precision^2) * (precision - y)

/-- A weak local oracle. -/
structure Observer (full : Prop) where
  eval : Read → ℝˢ
  realize (s : Hy (Finset Reader)) (t : Worlds) (hs : Fits s) (ht : Fits t) :
    ∃ σ : Hy Form,
      ★(Supports σ (fun _ => True)) ∧
      (full → ★[b := width](Supports σ (fun w => (w.card : ℝ) ≤ b ∧ t ⊆ w))) ∧
      ∀ f : Read, ★(f ∈ s) → eval f = ★(σ f)

variable {α : Type u} {I : Obj}

theorem Supports.mono {σ : Form} {P Q : World → Prop}
    (h : Supports σ P) (h₀ : ∀ w, P w → Q w) : Supports σ Q :=
  ⟨h.1,fun f B hb hp => h.2 f B hb (fun w hw => hp w (h₀ w hw))⟩

/-! ### Fits -/

@[internal] def rcard (s : Hy (Finset α)) : ℝˢ := ★((s.card : ℝ))

theorem Fits.ofBound {s : Hy (Finset α)} {b : ℝˢ} (hb : b ≼ₐ[horizonH] 1)
    (hs : rcard s ≤ b) : Fits s := by
  have h : 0 ≤ rcard s := by standardize; exact Nat.cast_nonneg _
  change rcard s ≼ₐ[horizonH] 1
  trop

theorem fits_empty : Fits (std (∅ : Finset α)) := by
  apply Fits.ofBound (b:=0) (by trop)
  standardize; simp

theorem fits_singleton (x : Hy α) : Fits (★(({x} : Finset α))) := by
  apply Fits.ofBound (b:=1) (by trop)
  standardize; simp

theorem Fits.union [DecidableEq α] {s t : Hy (Finset α)}
    (hs : Fits s) (ht : Fits t) : Fits (★(s ∪ t)) := by
  change rcard s ≼ₐ[horizonH] 1 at hs
  change rcard t ≼ₐ[horizonH] 1 at ht
  apply Fits.ofBound (b:=rcard s+rcard t) (by trop)
  standardize
  exact_mod_cast Finset.card_union_le s t

/-- Fit a Testable list. -/
theorem fits_range [Testable I] (f : I ⟶ᵢ fixed α) :
    ∃ s : Hy (Finset α), Fits s ∧ ∀ x : Hy α, ★(x ∈ s) ↔ ∃ i, f i = x := by
  have fin : HFinite I := Testable.finite
  obtain ⟨s,h,g⟩ : ∃ s : Hy (Finset α), rcard s ≤ ↑(hcard I) ∧
      ∀ x : Hy α, ★(x ∈ s) ↔ ∃ i, f i = x := by
    standardize with fin
    classical
    let := Fintype.ofFinite I
    refine ⟨Finset.univ.image f, ?_, by simp⟩
    rw [Nat.cast_le, Nat.card_eq_fintype_card]
    simpa using Finset.card_image_le (f:=f) (s:=Finset.univ)
  exact ⟨s,Fits.ofBound (testable_card _) h,g⟩

/-! ### Neighborhoods

Anchoring by agreement on any small family of readings.
-/

open Filter

variable {full : Prop} {ω : Observer full}

def Observer.around (ω : Observer full) : Filter (Observer full) where
  sets := {p | ∃ s : Hy (Finset Reader), Fits s ∧
    ∀ t : Observer full, (∀ f : Read, ★(f ∈ s) → t.eval f = ω.eval f) → p t}
  univ_sets := ⟨_,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,hs,h⟩ ss
    exact ⟨s,hs,fun t g => ss (h t g)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,hs,h⟩ ⟨s',hs',h'⟩
    refine ⟨_,hs.union hs',fun t g =>
      ⟨h t (fun f hf => g f ?_), h' t (fun f hf => g f ?_)⟩⟩
    · standardize with hf; exact Finset.mem_union_left _ hf
    · standardize with hf; exact Finset.mem_union_right _ hf

theorem Observer.of_around {p : Observer full → Prop} (h : ω.around.Eventually p) :
    p ω :=
  let ⟨_,_,g⟩ := h
  g _ (fun _ _ => rfl)

theorem Observer.agree (ω : Observer full) (f : Read) :
    ∀ᶠ t in ω.around, t.eval f = ω.eval f :=
  ⟨_,fits_singleton (★(f) : Hy Reader), fun _ g => g f (by standardize; simp)⟩

theorem Observer.agreeAll (ω : Observer full) [Testable I] (f : I ⟶ᵢ Read) :
    ∀ᶠ t in ω.around, ∀ i, t.eval (f i) = ω.eval (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range (★(f) : I ⟶ᵢ fixed Reader)
  refine ⟨s,hs,fun _ g i => g _ ?_⟩
  standardize with h
  exact (h _).mpr ⟨i,rfl⟩

/-- Optimization at a single observer for all menus with _robustly_
bounded values. Robustly here means with some small anchor. -/
structure Spec (ω : Observer full) : Prop where
  opt (s : Hy (Finset (Reader → Prop))) (hs : Fits s)
    (h : ∀ᶠ t in ω.around, ∀ m : Menu, ★(m ∈ s) →
      (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (t.eval f)) :
    ∃ p : Menu ⟶ᵢ Read, ∀ m : Menu, ★(m ∈ s) →
      p m ∈ m ∧ ∀ f ∈ m, Wins (ω.eval (p m)) (ω.eval f)

def Ready := ∃ ω : Observer True, Spec ω

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
