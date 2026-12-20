module

public import OAI.NumberTheory.BSD.C11.D.Display.Atlas
public import OAI.NumberTheory.BSD.C11.D.Display.Blocks
public import OAI.NumberTheory.BSD.C11.D.Display.ZMatrix
public import OAI.NumberTheory.BSD.C11.D.Random.Atlas
public import OAI.NumberTheory.BSD.MRP.Parity.Cut

/-!
# Degree of a display

Public API: instantiate section degree for families of lines,
with bounds and splitting on sector cuts. State the pencil gap
for the initial-stage application.
-/

public section
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C11.D

variable {C : Stage} [C.Full] {V : C.Obj} {ι S : Type}

namespace Display

variable (g : Display V ι S)

section Blocks

variable [Fintype S]

/-- Blocks decomposition by summand. -/
@[expose] def blocks : Blocks V.Cut S := MRP.Parity.blocks g.ρ Prod.fst

lemma blocks_block (s : S) : g.blocks.block s = g.sector {s} := rfl

lemma blocks_mask (I : Set S) : g.blocks.mask I = g.sector I :=
  MRP.Parity.blocks_mask g.ρ Prod.fst I

lemma blocks_split (Y : V.Cut) :
    g.blocks.Split Y ↔ ∀ s, (g.proj {s}).Stable Y :=
  MRP.Parity.blocks_split g.ρ Prod.fst Y

end Blocks

variable [Fintype ι] [Fintype S]

open Classical in
/-- Scalar degree on a probe; valid on good lines with AtlasGap. -/
def degree (L : Lines ι S) : (ι → ℤ) → Degree V.Cut :=
  if h : AtlasGap ∧ L.Good then
    letI := h.1
    (g.atlas h.2).degree
  else fun _ => 0

variable [AtlasGap] {L : Lines ι S}

lemma degree_eq (hL : L.Good) : g.degree L = (g.atlas hL).degree := by
  rw [degree, dite_eq_left ⟨inferInstance, hL⟩]

lemma degree_closed (hL : L.Good) (x : ι → ℤ) :
    (g.degree L x).Closed := by
  rw [g.degree_eq hL]
  exact (g.atlas hL).degree_closed x

lemma degree_nsmul (hL : L.Good) (x : ι → ℤ) (m : ℕ+) :
    g.degree L ((m : ℕ) • x) = (g.degree L x).scale ((m : ℕ)^2) := by
  rw [g.degree_eq hL]
  exact (g.atlas hL).degree_nsmul x m

lemma degree_d_le (hL : L.Good) {x : ι → ℤ} {hi : ℝ} {Y : V.Cut}
    (h : ∀ s, (L.q s x : ℝ) ≤ hi) (hY : (g.degree L x).reg Y) :
    (g.degree L x).d Y ≤ hi * len Y := by
  obtain ⟨_,hl⟩ := L.exists_lower x
  rw [g.degree_eq hL] at *
  exact (g.atlas hL).d_le_hi (g.isBand_top hL hl h) hY le_top

lemma degree_d_top (hL : L.Good) (x : ι → ℤ) :
    (g.degree L x).d ⊤ = ∑ s, L.q s x * len (g.sector {s}) := by
  obtain ⟨_,hl⟩ := L.exists_lower x
  obtain ⟨_,hh⟩ := L.exists_upper x
  rw [g.degree_eq hL]
  exact (g.atlas hL).d_band (g.isBand_top hL hl hh)

lemma degree_reg_sector (hL : L.Good) (x : ι → ℤ) (I : Set S) :
    (g.degree L x).reg (g.sector I) := by
  obtain ⟨_,hl⟩ := L.exists_lower x
  obtain ⟨_,hh⟩ := L.exists_upper x
  rw [g.degree_eq hL]
  exact (g.atlas hL).reg_band (g.isBand_sector hL (fun s _ => hl s) (fun s _ => hh s))

lemma degree_d_sector (hL : L.Good) (x : ι → ℤ) (I : Set S) :
    (g.degree L x).d (g.sector I) =
      ∑ s, I.indicator (fun i => L.q i x * len (g.sector {i})) s := by
  obtain ⟨_,hl⟩ := L.exists_lower x
  obtain ⟨_,hh⟩ := L.exists_upper x
  rw [g.degree_eq hL]
  exact (g.atlas hL).d_band (g.isBand_sector hL (fun s _ => hl s) (fun s _ => hh s))

lemma degree_d_singleton (hL : L.Good) (x : ι → ℤ) (s : S) :
    (g.degree L x).d (g.sector {s}) = L.q s x * len (g.sector {s}) := by
  rw [g.degree_eq hL]
  exact (g.atlas hL).d_band (g.isBand_singleton hL s x)

lemma degree_splitsBlocks (hL : L.Good) (x : ι → ℤ) :
    (g.degree L x).SplitsBlocks g.blocks where
  reg _ := g.degree_reg_sector hL x _
  top := by simp only [blocks_block, g.degree_d_top hL, g.degree_d_singleton hL]

end Display

/-- A site function independent of the summand. -/
@[expose] def Common (a : Site ι S → Kalg) : Prop :=
  ∃ f, a = f ∘ Prod.snd

namespace Pencil
open MRP.Parity

variable [Fintype ι] [DecidableEq ι] [Fintype S]
variable (π : S → Equiv.Perm ι) (T : Site (ι ⊕ ι) S → ι → GLbit Kalg)

/-- Regularity and trace inequality for the pencil grading of one cut. -/
structure Traced (g : Display V (ι ⊕ ι) S) (Y : V.Cut) : Prop where
  reg (δ : Bits ι) (x) :
    (g.degree (lines π δ) x).reg (pencilCut g.ρ Prod.fst π T δ Y)
  lower :
    ∑ δ : Bits ι, (-4 * ∑ i, (sign (δ i) : ℝ)) * len (pencilCut g.ρ Prod.fst π T δ Y) ≤
    ∑ δ : Bits ι, ∑ i : ι ⊕ ι,
      (g.degree (lines π δ) (Pi.single i 1)).d (pencilCut g.ρ Prod.fst π T δ Y)

/-- Pencil witnesses with bounded separation and grading estimate. -/
structure Witness (m : ℕ) : Prop where
  separated : Separated Prod.fst π T m Common
  localized : Localized Prod.fst T Common
  traced {C : Stage} [C.Full] {V : C.Obj} (g : Display V (ι ⊕ ι) S) (Y : V.Cut)
    (hs : ∀ b, (g.shift b).Stable Y)
    (hc : ∀ a, Common a → (g.ρ a).Stable Y) :
    Traced π T g Y

end Pencil

class PencilGap : Prop where
  witnesses : ∃ m : ℕ, ∀ {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]
    (π : S → Equiv.Perm ι), ∃ T, Pencil.Witness π T m

end OAI.NumberTheory.BSD.C11.D
