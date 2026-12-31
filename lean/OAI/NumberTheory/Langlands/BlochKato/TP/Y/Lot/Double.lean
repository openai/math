module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Path
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Cofinal

/-!
# Criticality of pair slots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Triangle Mark

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P} {D : Set (Cost P)}

/-- Parameters for a pin pair. -/
structure Double (L : Lot P) (A : Chart P) (w : Widths) (D : Set (Cost P)) (q : P) : Prop
    extends L.Proper A w where
  qb : Apart q L.b
  match_y : A.width q = A.width L.b
  base : L.d ∈ D
  dir : DirectedOn (· ≤ ·) D
  passage {e} : e ∈ D → Passage L.x L.y L.p q L.d e

namespace Double

variable {q : P} (h : L.Double A w D q)
include h

lemma boxed (s t : I) {e} (he : e ∈ D) : Passage L.x L.y L.p q (L.box s t) e := by
  refine Passage.trans ?_ (h.passage he)
  exact ⟨_, _, h.pa.smul (sub_nonneg.mpr (hi s)), h.qb.smul (sub_nonneg.mpr (hi t)),
    by rw [box_add_x, box_add_y, box_one]⟩

lemma square (H : Dock A w E W c) :
    L.Square D W (nick W L.y q) := by
  apply square_of_cofinal (nick_valid H.mono _ h.qb.fst) h.base h.dir
  intro s t d hd
  refine ⟨d, hd, le_rfl, ?_⟩
  rw [nick_eq _ _ _ _ (lo t)]
  have hx : A.width ((s : ℝ) • L.p) = A.wide w (.inl L.x) (L.box s t) := by
    rw [map_smul, smul_eq_mul, h.toProper.wide_x]
  have hy : A.width ((t : ℝ) • q) = A.wide w (.inl L.y) (L.box s t) := by
    rw [map_smul, smul_eq_mul, h.toProper.wide_y, h.match_y]
  have path := (h.boxed s t hd).scale (lo s) (lo t)
  exact ⟨H.twin_span h.ne path hx.le hy.le, H.twin_disj h.ne path hx hy⟩

end Double

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [Lattice P] in
lemma slot_nick (q : P) (s t : I) :
    L.slot D W (nick W L.y q) s t =
      widen D (fun d => twin W d (poi L.x ((s : ℝ) • L.p)) (poi L.y ((t : ℝ) • q))) := by
  simp only [slot_far, nick_eq _ _ _ _ (lo t), twin]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
