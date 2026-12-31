module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Ground
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Raw

/-!
# Slicing column relations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll

open ED ED.Torsion ED.Code

variable {P R V : Type} [CommRing R] [Algebra K0 R] [AddCommGroup V]
variable [AddCommGroup P] [Module ℝ P] [Lattice P]
variable [Division] [TorsionData] [Phases] [Division.Laws] [TorsionLaws]
variable {A : Chart P} {B : Budget R (Cost P)} {E : Point} [Module E.R R]
variable {h : V → ℝ} {m : ℕ → V → Mark R} (k : Scroll A B E h m) (g : Slot.Turn V)
include k

omit [Phases] in
theorem slice_rel (I : Band) {d s t} (hs : s ∈ unary d) (ht : t ∈ unary d)
    {x y} (r : (g.wall m).Rel d s t x y) :
    (g.wall m).Rel d s t (B.slice I x) (B.slice I y) := by
  intro a b hb
  have hc {f} := Edges.map_actor (g.wall m) (B.slice I) (by
    rintro _ (rfl|rfl|rfl) d f _
    all_goals exact (k.eval ..).1.slice_mul I) (a := a) (f := f)
  rw [← hc (Edges.along_test ht hb), ← hc (Edges.along_test hs hb), r a b hb]

theorem slice [InfiniteLaws] [Edges.ColumnAPI] : (g.wall m).Slice B.toSpectrum where
  smul I c x := by rw [Algebra.smul_def,Algebra.smul_def,(k.scalar c).1.slice_mul]
  theta I _ _ _ _ ht r := k.slice_rel g I (Edges.theta_mem _) ht r
  col I η s t _ _ r := k.slice_rel g I
    (Edges.ColumnAPI.unary_shift4 η s s.2) (Edges.ColumnAPI.unary_shift4 η t t.2) r

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
