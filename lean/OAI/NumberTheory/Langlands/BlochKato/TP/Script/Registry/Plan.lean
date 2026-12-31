module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Equations
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Fee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Plan

/-! # Plan for compiling the script with markers -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Poles Compiler Compiler.Mount MvPolynomial

variable {P V : Type}

/-- The letters supplied via arithmetic-axis stencils. -/
@[expose] public def Token.y : Token P V → Prop
  | .marker .. | .ink .. => False
  | _ => True

variable [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Setup

variable (s : Setup P V)

@[expose] public def plan (n : ℕ) : Plan n (Token P V) where
  contact i := s.contact i
  Y := Token.y
  mark i j r := .marker i j r

variable [Poles P]

/-- Prices for scalar marker contacts. -/
public structure Regulated : Prop where
  zero (a) : width (s.principal a) = 0
  le (a) (ha : IsIntegral ℤ a) (hn : a ≠ 0) :
    s.principal a ≤ strip (MPoly.h (C a : Binomial.Film))

variable {s}

public theorem Regulated.offset (hs : s.Regulated) (a) (r : ℝ) :
    Poles.offset (r • s.principal a) = r • s.principal a := by
  simp [offset_eq, hs.zero]

variable {n : ℕ} (s)

variable [PosSMulMono ℝ P] {s}

theorem Regulated.layout (hs : s.Regulated) :
    (s.plan n).layout.Valid (fee s.h n) where
  unique := by
    intro i j l l'
    change Token.ink (P := P) (V := V) i l = .ink j l' → _
    simp [Fin.val_inj]
  fee i l _ := by
    change envelope (read i) _ _ ≤ fee _ _ (.ink i l)
    rintro (j | ⟨j,k⟩)
    · rw [fee_ink_inl]
      by_cases h : i = j
      · simp [envelope, Mount.read, h]
      · simp [envelope, Mount.read, Fin.val_inj, h, Ne.symm h]
    · rw [fee_ink_inr]
      by_cases h : i = j
      · simp [envelope, Mount.read, h]
      · simp [envelope, Mount.read, Fin.val_inj, h, Ne.symm h]
        exact le_rfl
  scalar i a ha hn r hr := by
    refine ⟨fun _ _ _ h => (by cases h), ?_⟩
    change fee _ _ (.move i ((r : ℝ) • s.principal a)) ≤ envelope (read i) _ _
    rw [fee_move, hs.offset]
    rintro (j | ⟨j,k⟩)
    · rcases eq_or_ne j i with rfl | h
      · simp [envelope, Mount.read, cover_le, ← strip_eq]
        rw [← smul_eq_mul, map_smul]
        exact smul_le_smul_of_nonneg_left (hs.le _ ha hn) (by exact_mod_cast hr)
      · simp [envelope, Mount.read, h]
    · by_cases h : j = i <;> simp [envelope, Mount.read, h]
      exact le_rfl
  marker i j r hr := by
    refine ⟨fun _ _ _ h => (by cases h), ?_⟩
    change fee _ _ (.marker i j r) ≤ envelope (read i) _ _
    rw [fee_marker]
    rintro (k | ⟨k,l⟩)
    · by_cases h : k = i <;> simp [envelope, Mount.read, h]
      exact le_rfl
    · by_cases h : k = i
      · by_cases hl : l = j <;> simp [envelope, Mount.read, h, hl, Prod.mk_le_mk, hr]
        exact le_rfl
      · simp [envelope, Mount.read, h]

public theorem Regulated.valid (hs : s.Regulated) : (s.plan n).Valid (fee s.h n) where
  layout := hs.layout
  y t ht := by
    change t.y at ht
    refine ⟨?_, ?_⟩
    · rintro _ _ _ rfl; exact ht
    · intro ij
      cases t <;> first | contradiction | simp [fee,chargeAt,charge,doublet_snd]
  mark i j r := by
    refine ⟨fun h => h, fun _ _ _ h => (by cases h), ?_⟩
    change spot i j r ≤ fee _ _ (.marker i j r)
    rw [fee_marker]
    intro k
    simp [spot, Compiler.point, Pi.single_apply]
    split
    · exact le_rfl
    · simp only [neg_zero]
      exact le_rfl
  unique := by
    simp [plan, Fin.val_inj]
  scalar := fun _ _ _ _ _ _ => True.intro
  marker := fun _ _ _ _ => rfl
