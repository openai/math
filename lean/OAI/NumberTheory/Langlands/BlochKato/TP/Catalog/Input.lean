module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate

/-!
# Sharpness on plates

Positive bands; two active axes seated as Bool, varying on a plateau
where their widths are constant in frequency. Spectator factor as
in `Pad.Chart.rate`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad

variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [CommRing R]

def Panes (c : Catalog D P) (A : Chart P) (w : Widths)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] : Prop :=
  ∀ (i : Bool ↪ ℕ) {I : Band} {s d : Cost P},
    I.Pos → A.Flat w (row i) s → (∀ j, A.gw (.inl (i j)) d = 0) →
    c.Seated (B.ribbon I s) E.dime i d (A.rate w I (row i) s d)

variable {c : Catalog D P} {A : Chart P} {w : Widths}
variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]

theorem Panes.zero (h : c.Panes A w B E)
    (i : Bool ↪ ℕ) {I : Band} {s : Cost P} (hi : I.Pos) (hf : A.Flat w (row i) s) :
    let W := fun p => B.ribbon I s (seat i p)
    c.Sharp W (c.z W) E.dime (A.rest w (row i) s * I.mass 2) := by
  simpa only [Seated, zero_add, A.rate_of_on w on_zero, card_row, Fintype.card_bool]
    using h i hi hf (d := 0) (fun _ => map_zero _)

omit [Lattice P] in
theorem z_direct {L : Type*} [CompleteLattice L] (W : Cost P → L)
    (i : Bool ↪ ℕ) (d : D) (p : Bool → P) :
    c.z (fun q => W (seat i q)) d p = c.seam W (i false) (i true) d (seat i p) := by
  simpa only [zero_add] using c.z_seat W i d 0 p

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
