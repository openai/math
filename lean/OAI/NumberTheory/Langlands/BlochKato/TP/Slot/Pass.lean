module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Squeeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Ground

/-!
# Transfer pass
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open scoped NNReal
open Pad ED ED.Torsion ED.Code

variable {R D P V : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] [Phases]
variable [AddCommMonoid D] [Module ℝ≥0 D]
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

/-- Wall facts on a rectangle. -/
structure Sheet (E : Point) [Module E.R R] (wall : Wall R) (W : AddSubgroup R)
    (r : Rim) (pay : AddSubgroup R → Rate → Prop) : Prop where
  clean : wall.Clean W
  zero : wall.addCut W 0 = W
  sup (a b) : wall.addCut W (a ⊔ b) = wall.addCut W a ⊓ wall.addCut W b
  compact (b) : E.Compact (wall.addCut W b : Set R)
  volume (b) : E.dime (wall.addCut W b) = r.retained (Bill.total b)
  joint {Z ρ} (hp : pay Z ρ) (b : Bill) :
    r.Admits ρ.τ b.total → E.dime (wall.addCut W b ⊓ Z) = ρ.joint r b.total
  column {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : Torsion.P) (v : ι → R) (hv : ∀ i, v i ∈ W)
    (hr : ∀ i j,
      wall.Rel 4 (Edges.shift4 (-η) (f i)) (Edges.shift4 (-η) (f j)) (v i) (v j))
    (c : ι → K0) (hc : ∑ i, c i * (f i : Torsion.P → K0) 0 = 0) :
    ∑ i, c i • v i ∈ wall.addCut W (Finsupp.single (red η) 1)

/-- Our setting with a fixed turn. -/
structure Transit (A : Chart P) (w : Widths) (B : Budget R (Cost P))
    (E : Point) [Module E.R R] [B.Resonates E] [B.FiniteLength E]
    (c : Catalog D P) (h : V → ℝ) (g : Turn V) : Prop where
  excellent : Excellent A w B E
  triangular : c.Triangular
  width : c.width = A.width
  panes : c.Panes A w B E
  gallery : c.Gallery A w B E
  twins : A.Twins
  nn : ∀ u, 0 ≤ h u
  hz : 0 < h g.w

/-- Pass used for wall transfer. The flat ribbons provide
integer-order wall facts. -/
structure Pass (A : Chart P) (w : Widths) (B : Budget R (Cost P))
    (E : Point) [Module E.R R] [B.Resonates E] [B.FiniteLength E]
    (c : Catalog D P) (m : Mix D V) (h : V → ℝ) (g : Turn V)
    (wall : Wall R) : Prop extends Transit A w B E c h g where
  slice : wall.Slice B.toSpectrum
  sheet {I : Band} {s : Cost P} : I.Pos → A.Flat w g.axes s → ∀ p,
    Sheet E wall (B.ribbon I s p) ((Aspect.ribbon A w I s).rim g h p)
      (fun Z ρ => ∃ d, Ready c m h d g.u g.v ρ ∧ Z = c.seam (B.ribbon I s) g.x g.y d p)

omit [Division] [TorsionData] [Phases] in
theorem total_single (η : DeckMod) (k : ℕ) : Bill.total (Finsupp.single η k) = k :=
  Finsupp.sum_single_index rfl

variable {E : Point} [Module E.R R] {wall : Wall R} {W : AddSubgroup R}
variable {r : Rim} {pay : AddSubgroup R → Rate → Prop} (h : Sheet E wall W r pay)

include h

theorem Sheet.anti {a b : Bill} (hle : a ≤ b) :
    wall.addCut W b ≤ wall.addCut W a := by
  have e := h.sup a b
  rw [sup_eq_right.mpr hle] at e
  exact e.le.trans inf_le_left

theorem Sheet.sectors {ι : Type} [Fintype ι] [Nonempty ι]
    {η : ι → DeckMod} (he : Function.Injective η) (k : ι → ℕ) :
    E.dime (⨅ i, wall.addCut W (Finsupp.single (η i) (k i))) =
    r.retained (∑ i, (k i : ℝ)) := by
  classical
  let b (i : ι) : Bill := Finsupp.single (η i) (k i)
  have join (s : Finset ι) (hs : s.Nonempty) :
      (⨅ i ∈ s, wall.addCut W (b i)) = wall.addCut W (∑ i ∈ s, b i) ∧
      Bill.total (∑ i ∈ s, b i) = ∑ i ∈ s, k i := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp [b,total_single]
    | cons i s hi _ ih =>
      rw [Finset.sum_cons,Finset.sum_cons,Finset.cons_eq_insert,Finset.iInf_insert,ih.1]
      constructor
      · rw [← h.sup]
        congr 1
        ext x
        rw [Finsupp.sup_apply,Finsupp.add_apply]
        by_cases hx : η i = x
        · subst x
          have hz : (∑ j ∈ s, b j) (η i) = 0 := by
            rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun j hj => ?_
            have : η j ≠ η i := fun e => hi (he e ▸ hj)
            simp [b,this]
          simp [hz]
        · simp [b,Finsupp.single_apply,hx]
      · have e (a b : Bill) : (a+b).total = a.total + b.total :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [e,ih.2,total_single]
  obtain ⟨f,g⟩ := join Finset.univ Finset.univ_nonempty
  have a := congrArg E.dime f
  rw [h.volume,g] at a
  simpa [b] using a

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
