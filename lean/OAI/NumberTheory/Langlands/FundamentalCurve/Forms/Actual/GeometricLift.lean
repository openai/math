module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Instance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Unit

/-!
# Geometric characterization of bills and theta lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}
  [Theta k] [Valid k] [Good k] [Pieces k]

open Trop

variable [ProperTest k]
variable {ι : Type*} [Finite ι] {n : ℕ}

/-- Billing at a point over R with coordinates over S, using *any* finite
generating system. Cost agrees by properness. The point maps to the
rational-vector integral point p exactly (there is no choice of its denominator
in this relation). -/
lemma term_iff (a : Atom k n) {s : ι → a.L.sheaf.Sec} (hs : QC.Generates s)
    {f : R ⟶ S} {p : Phi R} {D : Trop k S} :
    BillAtom.Term a f p D ↔
    ∃ x, (RPt.of (a.u.app x) : RPt R) = p ∧
      ∃ e : a.L.Frame (a.J.space.map f x), cost e hs = D := by
  constructor
  · rintro ⟨v, h, rfl⟩
    obtain ⟨x, y, hx, hy, b, e, rfl⟩ := h
    subst y
    exact ⟨x, hx, e, cost_eq a.J.proper e hs (generates_basis b a.generated)⟩
  · rintro ⟨x, hx, e, rfl⟩
    obtain ⟨b⟩ := a.basis
    refine ⟨_, ⟨x, _, hx, rfl, b, e, rfl⟩, ?_⟩
    exact cost_eq a.J.proper e (generates_basis b a.generated) hs

lemma term_id_iff (a : Atom k n) {s : ι → a.L.sheaf.Sec} (hs : QC.Generates s)
    {p : Phi R} {D : Trop k R} :
    BillAtom.Term a (𝟙 _) p D ↔
    ∃ x, (RPt.of (a.u.app x) : RPt R) = p ∧ ∃ e : a.L.Frame x, cost e hs = D := by
  rw [term_iff a hs]
  refine exists_congr fun x => ?_
  rw [Space.map_id]

variable {s : ι → (L2 k).sheaf.Sec}

lemma theta_term_id_iff (hs : QC.Generates s) {p : Phi R} {D : Trop k R} :
    (BillAtom.theta k).Term (𝟙 _) p D ↔
    ∃ x, (RPt.of x : RPt R) = p ∧ ∃ e : (L2 k).Frame x, cost e hs = D :=
  term_id_iff (basicAtom k) hs

/-- Theta lifts, directly on actual points and frames (fc:pairing:extension). -/
lemma lift_iff (hs : QC.Generates s) {p : Phi R} {D : Trop k R} :
    Phi.Lift p D ↔
      ∃ (d : ℕ), 0 < d ∧ ∃ x, (RPt.of x : RPt R) = d • (p : RPt R) ∧
        ∃ e : (L2 k).Frame x, cost e hs = (2 * (d:ℚ)^2) • D := by
  simp only [Phi.Lift, theta_term_id_iff hs]

lemma exists_lift (h : IsFlatRing R) (p : Phi R) : ∃ D, Phi.Lift p D := by
  obtain ⟨b⟩ := (Valid.basis (k := k))
  have hb := generates_basis b Valid.generated
  obtain ⟨d, hd, x, hx⟩ := RPt.den p
  obtain ⟨e⟩ := nonempty_frame (L := L2 k) (x := x) h
  exact ⟨_, Phi.lift_of_term hd ((theta_term_id_iff hb).mpr ⟨x, hx.symm, e, rfl⟩)⟩

omit [ProperTest k] in
lemma unit_coord (h : ManyUnits k R) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ u, (BillAtom.theta k).Coord (𝟙 _) (d • p) u ∧
      u none = 1 ∧ ∀ i, IsUnit (u i) := by
  obtain ⟨d, hd, x, hx⟩ := RPt.den p
  obtain ⟨b, e, he, he'⟩ := unit_coords (L := L2 k) Valid.basis.some Valid.generated h x
  exact ⟨d, hd, _, theta_coord_id_iff.mpr ⟨x, hx.symm, b, e, rfl⟩, he, he'⟩

omit [ProperTest k] in
lemma fresh_coord {f : R ⟶ S} {c : S} (hc : FreshUnit f c) (hc' : FreshUnit f (c+1)) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ D, (BillAtom.theta k).Term f (d • p) D ∧
      ∃ v : Sˣ, |D - pair k (v : S)| ≤ pair k c := by
  obtain ⟨b⟩ := (Valid.basis (k := k))
  have hb := generates_basis b Valid.generated
  obtain ⟨d, hd, x, hx⟩ := RPt.den p
  obtain ⟨e, h₁, h₂⟩ := fresh_coords (L := L2 k) hb hc hc' x
  have he : (BillAtom.theta k).Coord f (d • p) (vec e b) :=
    theta_coord_iff.mpr ⟨x, hx.symm, b, e, rfl⟩
  exact ⟨d, hd, _, he.isTerm, h₂.unit, shear_estimate he.spans h₁⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
