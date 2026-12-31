module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Value
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Packing affordable rows under a common ceiling

Packing for the one-step marginal estimate:
`Desk.fit` produces a single row of the packing,
using a sale which pays for the actual intersection.
`Geometry.load` will repeat to cover the column.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Langlands

open Set _root_.Filter Function Langlands.TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

variable {P P' : Panel T} {i : ℝ}

/-- Fit a vector space under a given ceiling. Must cover
the part of a given row X along a fixed column R. -/
def Fits (P : Panel T) (i μ : ℝ) (R : MP G ℝ) (C : Cut S) (X : MP G ℝ) (c : ℝ) : Prop :=
  ∃ Z, P.box.Has Z ∧ (T.gauge i).Paid Z ∧ Z ≤ C ∧
    P.row X ⊓ P.col R ≤ Z ∧ P.gross i μ Z ≤ c

lemma Geometry.load (w : Geometry T) (hp : P.Fresh i) {μ} (hm : 0 ≤ μ)
    {C} (hc : P.box.Has C) {R : MP G ℝ} {u c} (hu : 0 ≤ u)
    (fit : ∀ B, ∃ X, X.mass = u ∧ B + X = B ⊔ X ∧ Fits P i μ R C X c)
    {N : ℕ} (full : N*u = P.d) :
    ∃ Z, P.box.Has Z ∧ (T.gauge i).Paid Z ∧ Z ≤ C ∧
      P.col R ≤ Z ∧ P.gross i μ Z ≤ N*c := by
  suffices ∀ n : ℕ, n*u ≤ P.d →
      ∃ B, B.mass = n*u ∧ Fits P i μ R C B (n*c) by
    obtain ⟨B, hb,Z,hz,pz,top,covers,cost⟩ := this N full.le
    rw [w.row_full P (hb.trans full), inf_eq_right.mpr (w.has_den ..).2] at covers
    exact ⟨Z,hz,pz,top,covers,cost⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    intro _
    have fl := w.flat hp
    refine ⟨0,MP.mass_zero,P.box.lo,⟨le_rfl,P.box.le⟩,
      (T.gauge i).paid_flat fl, hc.1, inf_le_left.trans_eq P.den_zero, ?_⟩
    simp [Panel.gross,(T.gauge i).cash_flat fl,Ivl.size_lo]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    intro le
    obtain ⟨B,hb,Z,hz,pz,top,covers,cost⟩ := ih ((le_add_of_nonneg_right hu).trans le)
    obtain ⟨X,hx,add,W,hw,pw,top',covers',cost'⟩ := fit B
    have room : B.mass + X.mass ≤ P.d := by rwa [hb,hx]
    exact ⟨B+X, by rw [MP.mass_add,hb,hx], Z ⊔ W, hz.sup hw, pz.sup pw, sup_le top top',
      (w.corner_sup P add room R).trans (sup_le_sup covers covers'),
      (Panel.gross_add hm hz hw pz pw).trans (add_le_add cost cost')⟩

lemma Arrow.separate (w : Geometry T) {a} (ha : Arrow P P' a)
    {k} (hk : P.band k ≤ a.ker)
    {A X : MP G ℝ} (add : A + X = A ⊔ X) (room : A.mass + X.mass ≤ P'.d)
    (B : MP G ℝ) :
    a.image ((P.band k ⊔ P.den A B) ⊓ P.row X) ≤ P'.col B := by
  refine le_trans (le_inf ?_ ?_) (w.separate P' add room B)
  · refine le_trans (Cut.image_mono le_rfl
      (inf_le_left.trans (sup_le (hk.trans le_sup_right) le_sup_left))) ?_
    rw [a.image_sup_ker]
    exact ha.image ..
  · exact le_trans (Cut.image_mono le_rfl
      (inf_le_right.trans (w.den_mono P le_rfl zero_le))) (ha.image ..)

/-- A sale pays for the intersection. -/
lemma Sale.cost {f p X} (sale : Sale P i f p X) {Z} (hz : P.box.Has Z)
    (px : P.box.Has (P.row X))
    (pz : (T.gauge i).Paid Z) (le : P.row (.single i f) ≤ Z)
    (μ : ℝ) :
    P.gross i μ (Z ⊓ P.row X) ≤
      P.net i (p+μ) Z - P.net i (p+μ) (Z ⊔ P.row X) + μ * P.box.size (P.row X) := by
  rw [Panel.net_eq hz, Panel.net_eq (hz.sup px)]
  unfold Panel.gross
  have s := sale Z pz le
  rw [P.box.gap_eq_size_sup_sub, sup_comm (P.row X)] at s
  linear_combination s + μ * P.box.size_sup_add_size_inf Z (P.row X)

lemma Desk.fit (b : Desk T) {a} (ha : Arrow P P' a)
    {f g} (hf : Fuel T f) (hg : Fuel T g)
    {k} (hk : P.band k ≤ a.ker)
    {p u L d e} (hp : P.At i L L)
    (sell : Selling P i f p u) (hd : f.mass < d) (he : g.mass < e)
    (small : u ≤ L) (room : L - d + f.mass + u ≤ P'.d)
    {A Y : MP G ℝ} (fa : A.Fresh i) (fy : Y.Fresh i)
    (ma : A.mass = L-d) (my : Y.mass = L-e)
    (B : MP G ℝ) :
    ∃ X, X.mass = u ∧ B + X = B ⊔ X ∧
      Fits P i g.moment (.single i g)
        (a.rev.image (P'.col (Y + .single i g))) X
        (b.ask i f g k (p + g.moment) d e -
          b.ask i f g k (p + g.moment) (d-u) e + g.moment * (u*L)) := by
  obtain ⟨X,fx,mx,add,add',sale⟩ := sell (A + .single i f) B
  have hX : P.box.Has (P.row X) := b.has_den ..
  have pX := (T.gauge i).paid_flat (b.flat_row P hp.fresh fx)
  have at₀ := hp.cut_to fa fy ma my
  let Z := (P.cut A Y).span i f g k
  have z : Z = _ := b.span_cut ..
  have hZ : P.box.Has Z := z.symm ▸ (b.has_band ..).sup (b.has_den ..)
  have pZ := (b.cap at₀ hf hg hd he k).1
  refine ⟨X, mx, add', Z ⊓ P.row X, hZ.inf hX, pZ.inf pX, ?_, ?_, ?_⟩
  · rw [← ha.hom.image_le_iff (hZ.inf hX) (b.has_den ..), z]
    exact ha.separate b.toGeometry hk add (by rwa [MP.mass_add,MP.mass_single,ma,mx]) _
  · rw [z]
    exact le_inf (inf_le_right.trans ((b.den_mono P zero_le le_add_self).trans
      le_sup_right)) inf_le_left
  · have at₁ : (P.cut (A+X) Y).At i (d-u) e :=
      hp.cut_to (fresh_add fa fx) fy (by rw [MP.mass_add,ma,mx]; ring) my
    have more : (P.cut (A+X) Y).span i f g k = Z ⊔ P.row X := by
      rw [z, b.span_cut, add_right_comm, add, sup_assoc,
        Panel.row, ← b.den_sup, sup_eq_left.mpr zero_le]
    have width : P.box.size (P.row X) = u*L := by
      have le := X.mass_nonneg
      rw [b.row_size P (by rwa [hp.left,mx]) (hp.right.symm ▸ le.trans (mx.le.trans small)),
        mx,hp.right]
    rw [b.ask_eq at₀, b.ask_eq at₁, P.net_cut, P.net_cut, more, ← width]
    exact sale.cost hZ hX pZ (by
      rw [z]
      exact (b.den_mono P le_add_self zero_le).trans le_sup_right) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
