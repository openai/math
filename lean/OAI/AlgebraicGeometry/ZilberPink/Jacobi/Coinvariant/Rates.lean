module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.GroupDiagram
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Representation
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Bounds
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupQuotients

/-!
# A double rate action

We use the big tautological representation and its dual together,
to build the desired quotient representation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink

variable {J S B : PointedDomain} (d : Score J S B)

lemma twisted {G H : QGrp} (r : G.Hom H) (σ) (g) :
    twist σ (r.rep g) = r.rep (G.gal σ g) :=
  congrArg H.std (r.gal σ g).symm

abbrev space (B : PointedDomain) := B.P.n × B.P.n

namespace Score

/-- The diagonal action. -/
def diag : J.P.Rep (space B) :=
  QGrp.ofRep (boat.comp (d.I.rep.prod d.I.rep))
    (regular_boat.comp (d.I.regular_rep.prodMk d.I.regular_rep))
    (by
      intro σ _ g hg _
      let x : J.P := ⟨g,hg⟩
      change twist σ (boat (d.I.rep x,d.I.rep x)) =
        boat (d.I.rep (J.P.gal σ x),d.I.rep (J.P.gal σ x))
      rw [boat_twist, twisted])

lemma diag_eq (g) :
    d.diag.rep g = boat (d.I.rep g,d.I.rep g) := rfl

section
variable {G : QGrp} (r : J.P.Hom G)

def flow : Stream G.n where
  f z := r.rep (d.n z)
  reg := r.regular_rep.comp d.n_reg
  zero := by rw [d.n_zero,map_one]
  add x y := by rw [d.n_add,map_mul]

lemma flow_twist (σ z) :
    twist σ ((d.flow r).f z) = (d.flow r).f (σ z) := by
  simp only [flow,twisted,d.n_gal]

lemma flow_Q : IsRationalPoint ℚ (d.flow r).N := by
  intro σ _
  rw [Stream.N,twist_nilLog,d.flow_twist,map_one]

lemma flow_act (g z) :
    r.rep g * (d.flow r).f z * (r.rep g)⁻¹ =
      (d.flow r).f (d.m g * z) := by
  simp only [flow,← map_inv,← map_mul,d.conj_n]

lemma flow_scale (g) :
    (r.rep g).val * (d.flow r).N * (r.rep g)⁻¹.val =
      (d.m g).val • (d.flow r).N :=
  Stream.conj _ (by rw [d.flow_act,mul_one])

end

abbrev E := d.flow d.I

def U : Stream (space B) where
  f z := boat (d.E.f z,d.E.f (2*z))
  reg := regular_boat.comp (d.E.reg.prodMk (d.E.reg.comp (regular_const.mul regular_id)))
  zero := by rw [mul_zero,d.E.zero]; exact map_one boat
  add x y := by rw [mul_add,d.E.add,d.E.add,← map_mul]; rfl

lemma U_Q : IsRationalPoint ℚ d.U.N := by
  intro σ _
  simp only [Stream.N,twist_nilLog,U,boat_twist,d.flow_twist,map_one,mul_one,map_ofNat]

lemma flow_diag :
    (d.flow d.diag).N = paddle d.E.N d.E.N := by
  have h := deriv_boat (d.E.deriv 0) (d.E.deriv 0)
  rw [show boat (d.E.f 0,d.E.f 0) = 1 by rw [d.E.zero]; exact map_one boat,
    Units.val_one,one_mul] at h
  exact (d.flow d.diag).deriv_zero.unique h

lemma U_N :
    d.U.N = paddle d.E.N ((2:ℂ) • d.E.N) := by
  have h : HasDerivAt (fun z => (d.E.f (2*z)).val)
      ((d.E.f (2*0)).val * ((2:ℂ) • d.E.N)) 0 := by
    rw [Matrix.mul_smul]
    exact (d.E.deriv _).scomp (h:=fun z => 2*z) 0
      (by simpa using (hasDerivAt_id' (0:ℂ)).const_mul 2)
  have g := deriv_boat (d.E.deriv 0) (b:=fun z => d.E.f (2*z)) h
  rw [show boat (d.E.f 0,d.E.f (2*0)) = 1 from d.U.zero,
    Units.val_one,one_mul] at g
  exact d.U.deriv_zero.unique g

lemma diag_act (g z) :
    d.diag.rep g * d.U.f z * (d.diag.rep g)⁻¹ = d.U.f (d.m g * z) := by
  rw [diag_eq]
  dsimp only [U]
  rw [← map_inv boat,← map_mul,← map_mul]
  apply congrArg boat
  rw [mul_left_comm (2:ℂ) (d.m g)]
  exact Prod.ext (d.flow_act ..) (d.flow_act ..)

lemma diag_scale (g) :
    (d.diag.rep g).val * d.U.N =
      (d.m g).val • d.U.N * (d.diag.rep g).val := by
  rw [← d.U.conj (by rw [d.diag_act,mul_one]),mul_assoc,Units.inv_mul,mul_one]

def V : Stream (space B) where
  f z := boat (B.P.std (d.opp z),B.P.std (d.opp (z/2)))
  reg := by
    simp only [div_eq_mul_inv]
    have r := d.opp_reg.subtype_val
    exact regular_boat.comp (r.prodMk (r.comp (regular_id.mul regular_const)))
  zero := by rw [zero_div,d.opp_zero,map_one]; exact map_one boat
  add x y := by rw [add_div,d.opp_add,d.opp_add,map_mul,map_mul,← map_mul boat]; rfl

lemma cell_weighted (t : ℂˣ) (r : ℂ) (hr : r ≠ 0) :
    d.I.rep (d.w t) * B.P.std (d.opp (t/r)) =
      d.E.f (r*(t.val-1)) * B.P.std (d.opp (1/r)) * d.E.f (r*(t.val⁻¹-1)) := by
  suffices d.I (d.w t) * d.opp (t/r) =
      d.I (d.n (r*(t.val-1))) * d.opp (1/r) * d.I (d.n (r*(t.val⁻¹-1))) by
    have := congrArg B.P.std this
    simp only [map_mul] at this
    exact this
  rw [d.cell _ _ t (by field_simp; ring), mul_assoc (_ * _), ← map_mul, ← d.n_add,
    show _ + r*(t.val⁻¹-1) = 0 by field_simp; ring,d.n_zero,map_one,mul_one,
    show 1/r/t = (t:ℂ)/r/t^2 by field_simp,← d.conj_opp,mul_assoc,inv_mul_cancel,mul_one]

lemma low {k v} (h : ((d.U.f (-1)).val - 1)^k *ᵥ v = 0) :
    ReturnEstimates (fun t => (d.diag.rep (d.w t)).val) k v := by
  apply Jacobi.low d.U d.V _ _ h
  intro t
  rw [diag_eq]
  dsimp only [U,V]
  simp only [← map_mul boat]
  apply congrArg boat
  apply Prod.ext
  · simpa only [div_one,one_mul] using! d.cell_weighted t 1 one_ne_zero
  · exact d.cell_weighted t 2 (by simp)

end Score
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
