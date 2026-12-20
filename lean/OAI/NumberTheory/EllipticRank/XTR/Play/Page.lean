module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

@[scoped trop_unfold] abbrev cap := QN 503600000

/-- Integer coefficient (|·| ≤ cap) or special variance instruction. -/
abbrev Cell := HFin (cap+cap+1+1)

@[internal] def variance : Cell := ★(Fin.last _)
@[internal] def val (c : Cell) : ℤˢ := ★[cap := cap]((c.val : ℤ) - cap)

@[internal] def entr (x : ℤˢ) : Cell :=
  ★[cap := cap](⟨min (x+cap).toNat (cap+cap), by omega⟩)

theorem val_le (c) : |val c| ≤ (cap : ℤˢ) + 1 := by standardize; rw [abs_le]; omega
theorem val_entr {x} (h : |x| ≤ (cap : ℤˢ)) : val (entr x) = x := by
  standardize with h; rw [abs_le] at h; dsimp; omega
@[simp] theorem entr_ne (x) : entr x ≠ variance := by
  standardize; simp only [Fin.last, Fin.mk.injEq]; omega

/-- Instructions (one for each index). -/
abbrev Page := Bank ⟶ᵢ Cell
abbrev EndPos := HFin (N+1)
/-- Which bank, program and prefix end position. -/
abbrev Row := Bit ×ᵢ Page ×ᵢ EndPos

abbrev Weights := Bank ⟶ᵢ fixed ℤ
def Valid (v : Weights) : Prop := ∀ i, |v i| ≤ (cap : ℤˢ)

/-- Program of coefficients (intended Valid). -/
@[internal] def linear (v : Weights) : Page := ★[k := cap](fun i => ⟨min (v i+k).toNat (k+k), by omega⟩)

@[simp] theorem linear_apply (v i) : linear v i = entr (v i) := by standardize; rfl

/-- Program all variance. -/
@[internal] def spread : Page := ★[v := variance](fun _ => v)
@[simp] theorem spread_apply (i) : spread i = variance := by standardize; rfl

@[internal] def endPos (n : ℕˢ) : EndPos :=
  ★[k := N](⟨min n k, by omega⟩)

theorem fits_page : Fits Page := (.of (by xtrop +cash) : Fits Cell).arr (by trop)

theorem fits_row : Fits Row := fits_bit.prod (fits_page.prod (.of (by xtrop +cash)))

scoped instance : HFinite Page := by standardize; infer_instance
scoped instance : Testable Row := fits_row.test

/-- Index every token (base pages or computed pages). Some duplication permitted. -/
abbrev Name := Bit ×ᵢ Reads ×ᵢ Row
/-- Name with sign bit. -/
abbrev Tok := Name ×ᵢ Bit

def route (β : Type*) (base : Reads → β) (path : Row → β) (t : Name) : β :=
  open Classical in if ifst t = plus then base (ifst (isnd t)) else path (isnd (isnd t))

def readName (r : Reads) : Name :=
  ipair plus (ipair r (ipair live (ipair spread (endPos 0))))

def pathName (b : Bit) (q : Page) (t : ℕˢ) : Name :=
  ipair minus (ipair ∅ (ipair b (ipair q (endPos t))))

@[legal] theorem legal_read : Legal readName := by unfold readName; legal
@[legal] theorem legal_path : Legal pathName := by unfold pathName; legal

theorem fits_tok : Fits Tok := (fits_bit.prod (fits_reads.prod fits_row)).prod fits_bit
scoped instance : Testable Tok := fits_tok.test

end OAI.NumberTheory.RankCircuits.XTR.Player
