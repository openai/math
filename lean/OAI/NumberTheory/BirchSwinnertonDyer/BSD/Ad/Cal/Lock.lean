module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Input

/-!
# Interface for arithmetic gates

`CanForge` is the statement needed for calibration, proved by the arithmetic
gate construction. Heights, operator costs and proofs of meromorphic remit
are only tested at the replica ultrafilter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open Filter Topology H.Row Door Sample Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  (b : Batch L t a) (q : b.J → Quill) (T : Tile)

/-- Shortened Quill endpoint (used to connect through gates). -/
def port (τ : ℂ) : Position b :=
  b.points (fun j => (q j).short T.k) τ

/-- Laurent endomorphism slot for a tile. -/
abbrev StripOp (j : ℕ) := Mat (T.board b.I j) (T.board b.I j) Sample.Poly

/-- Candidate lock: a common finite-extension bound and radius, and the
family of arithmetic gates on this tile (at all mode scales). -/
structure Lock where
  K : SubNF
  ρ : ℝ
  G (j : ℕ) : StripOp b T j

variable {b T}

instance : Inhabited (Lock b T) := ⟨⟨⊥,1/2,fun _ => 1⟩⟩

/-- Conditions on a lock. Separate shrinkage (`D`) and spelling
accuracy (`γ`). -/
structure Locked (U : OpenSubgroup L.G) (c β D C γ : ℝ) (l : Lock b T) : Prop where
  finite : FiniteDimensional ℚ l.K
  radius : l.ρ ∈ Set.Ioo (0:ℝ) 1
  height (j : ℕ) : Affordable spine l.K (l.G j) (T.R / (T.k:ℝ)^γ)
  spells (j : ℕ) (g : L.G) (hg : g ∈ U) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = l.ρ) :
    ∃ (τ : ℂ) (p : ℤ), IsPhase T c β τ ∧
      Spells b T j (Real.exp (-D * T.k)) C ((T.k:ℝ)^γ * T.R) (port b q T τ) p g
        (eval (l.G j) g.val z)

def Forge (U : OpenSubgroup L.G) (l h : ℕ) (c β D : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ m in atTop, ∃ lock : Lock b ⟨l,h,m⟩, Locked q U c β D C γ lock

/-- Statement of the arithmetic gate theorem, for any requested
shrinking exponent (`D`). -/
def CanForge : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
   (b : Batch L t a) (q : b.J → Quill),
  ∃ U : OpenSubgroup L.G,
    ∀ (l h : ℕ), 1 ≤ l → 1 ≤ h →
      ∀ (c β : ℝ), 0 < c → β ∈ Set.Ioc (0:ℝ) 1 → ∀ D, 0 < D → Forge q U l h c β D

variable {q} {U U' : OpenSubgroup L.G} {c β D C γ D' C' γ' : ℝ}

theorem Locked.mono {l : Lock b T} (h : Locked q U c β D C γ l)
    (hU : U' ≤ U) (hD : D' ≤ D) (hC : C ≤ C') (hg : γ' ≤ γ) :
    Locked q U' c β D' C' γ' l where
  finite := h.finite
  radius := h.radius
  height j := (h.height j).mono (div_le_div_of_nonneg_left T.R_pos.le
    (Real.rpow_pos_of_pos T.k_pos' _) (Real.rpow_le_rpow_of_exponent_le T.k_one hg))
  spells j g hm z hz := by
    obtain ⟨τ,p,hτ,hs⟩ := h.spells j g (hU hm) z hz
    exact ⟨τ,p,hτ,hs.mono (by gcongr) hC
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le T.k_one hg) T.R_pos.le)⟩

theorem Forge.mono {l h : ℕ} (hf : Forge q U l h c β D)
    (hU : U' ≤ U) (hD : D' ≤ D) : Forge q U' l h c β D' := by
  obtain ⟨C,hC,γ,hγ,he⟩ := hf
  refine ⟨C,hC,γ,hγ,he.mono fun _ hl => ?_⟩
  obtain ⟨lock,hl⟩ := hl
  exact ⟨lock,hl.mono hU hD le_rfl le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
