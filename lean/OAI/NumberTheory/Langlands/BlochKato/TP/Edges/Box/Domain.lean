module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget
public import OAI.NumberTheory.Langlands.ED.Pencil

/-!
# Diagonal domain
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Filter Topology

def degree (U : Wid) : D := Function.invFun Width.diag U

theorem degree_diag (d) : degree (Width.diag d) = d := by
  apply Function.leftInverse_invFun
  intro d e h
  ext i
  have q := congrArg (fun w => w.val i i) h
  simpa [Width.diag_val] using q

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

def budget (b : Box E R Γ) (C) (U) := C + b.toll (degree U)

def band (b : Box E R Γ) (S : Slot E R Γ) (C : I → Γ) : Set Wid :=
  {U | b.At S C (degree U) U (b.budget C U)}

theorem band_at {U} (g : U ∈ b.band S C) : b.At S C (degree U) U (b.budget C U) := g

theorem At.band_mem {d U A} (g : b.At S C d U A) : U ∈ b.band S C := by
  change b.At _ _ _ _ _
  have e : degree U = d := by rw [g.diag,degree_diag]
  rw [budget,e, ← g.shift]
  exact g

theorem diag_band {d} (g : b.Wide S (C + b.toll d)) : Width.diag d ∈ b.band S C :=
  At.band_mem ⟨rfl,rfl,g⟩

variable [Lattice Γ] [Division] [TorsionData]

namespace Valid
variable (h : b.Valid)
include h

private theorem slack (g : b.Wide S C) :
    ∃ d, (∀ i, d i < 0) ∧ b.Wide S (C + b.toll d) := by
  have one (i : I) (c : ℝ) (e : c < b.width (C i)) :
      ∃ q : ℚ, q < 0 ∧ c < b.width (C i) + q * b.height i := by
    rcases (h.height_nn i).eq_or_lt with hz|hp
    · exact ⟨-1,by norm_num,by rwa [← hz,mul_zero,add_zero]⟩
    obtain ⟨q,l,r⟩ := exists_rat_btwn
      (div_neg_of_neg_of_pos (sub_neg.mpr e) hp)
    exact ⟨q,by exact_mod_cast r, sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hp).mp l)⟩
  obtain ⟨u,l,l'⟩ := one 0 _ g.1
  obtain ⟨v,m,m'⟩ := one 1 _ g.2.1
  obtain ⟨w,r,r'⟩ := one 2 _ g.2.2
  refine ⟨![u,v,w], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact l
    · exact m
    · exact r
  · simp only [Wide,x,y,z,h.width_toll]
    exact ⟨l',m',r'⟩

theorem beneath {U} (g : b.good S C U) :
    ∃ V ∈ b.band S C, Width.Positive (U - V) := by
  obtain ⟨d,g,p⟩ := g
  obtain ⟨e,m,w⟩ := h.slack g
  rw [add_assoc, ← b.toll_add] at w
  refine ⟨_,diag_band w,?_⟩
  have hp : (Width.diag (-e)).Positive :=
    (Width.positive_diag_iff _).mpr (fun i => neg_pos.mpr (m i))
  have s : Width.diag e + Width.diag (-e) = 0 := by
    rw [← Width.diag_add,add_neg_cancel,Width.diag_zero]
  rw [Width.diag_add, sub_add_eq_sub_sub, sub_eq_add_neg _ (Width.diag e),
    neg_eq_of_add_eq_zero_right s, add_comm]
  exact hp.add_nonneg p

theorem completion {U} :
    U ∈ completed (b.band S C) ↔ b.good S C U := by
  constructor
  · rintro (g|⟨V,g,p⟩)
    · exact (band_at g).good
    · exact good_plus (band_at g).good p.nonneg
  · exact fun g => .inr (h.beneath g)

theorem domain [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ] (g : b.Wide S C) :
    IsDomain (b.band S C) where
  nonempty := ⟨0,(here g).band_mem⟩
  add_diag _ u d n := by
    rw [(band_at u).diag, ← Width.diag_add]
    apply diag_band
    rw [b.toll_add, ← add_assoc]
    exact (h.there (band_at u).wide n).wide

end Valid
end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
