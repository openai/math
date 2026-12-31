module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Dots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.FixedHit

/-!
# The sign and normalization of the point orientation

On connected X, d>0, the point hit (from Z's diagonal calculus)
is the *negative* of our desired unit integral class. Indeed one
sees this on projective space by the cone relation (§ Z). Pullback
at a transverse fibre counts exactly the points. This implies the
`Oriented` criterion and thus `Numerical`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R] {T : HTheory K R}
variable {X : Over (spec K)} {d : ℕ}

lemma Forms.square_dim (g : Forms K) (hx : CSP X) (hxd : dim X.left = d) :
    Nonempty (Square X d) := by
  obtain ⟨n,⟨S⟩⟩ := g.square hx
  obtain rfl : d = n := by exact_mod_cast hxd.symm.trans S.dim_eq
  exact ⟨S⟩

lemma PD.bounds {S : Square X d} {z} (pd : T.PD S z) : T.DualityBounds X d :=
  ⟨pd.finite,fun _ => pd.vanishes,pd.finrank_eq⟩

namespace EtaleLaws

variable [IsAlgClosed K] [TestChartAPI] [CartierAPI]
variable (h : T.EtaleLaws) (G : Geometry K) (res : HasResolutions K)
include h G res

lemma point_duality (hx : CSP X) (hxd : dim X.left = d) (hd : 0 < d) :
    T.DualityBounds X d ∧
    ∃ (z : T.H X (2*d)) (tr : T.H X (2*d) ≃ₗ[R] R),
      T.PointHit d z ∧ tr z = 1 := by
  obtain ⟨S⟩ := G.toForms.square_dim hx hxd
  obtain ⟨ρ⟩ := res (S.diagonal hd)
  let r := h.residue G.toForms G.toCones hd ρ
  have pd := h.residue_pd G r
  exact ⟨pd.bounds, _, LinearEquiv.ofBijective _ pd.orientation_bijective,
    h.residue_point G r, pd.orientation_pt⟩

lemma projective_hit (hd : 0 < d) :
    T.PointHit d (- (T.H (proj K (d+1))).pow (T.c _ (projO K (d+1))) d) := by
  have hp := G.projCSP _ (Nat.zero_lt_succ d)
  obtain ⟨-,z,-,hz,-⟩ := h.point_duality G res hp (G.projDim d) hd
  obtain ⟨A⟩ := G.cone d hd
  refine Eq.mp (congrArg (T.PointHit d) (h.unique G (G.toForms.projIntegral d)
    (G.point_good hp hd (G.projDim d) A.v) (hz A.v) ?_)) hz
  rw [(G.point_defines hp.toSP A.v).unique A.defines_v]
  exact ⟨_, A.π, A.sp.proper, A.isoOver, A.stamp, A.ideal, h.cone_pow G.toForms G.toCones A⟩

lemma front_sign (hx : CSP X) (hxd : dim X.left = d) (hd : 0 < d)
    {z : T.H X (2*d)} (hz : T.PointHit d z) (p : Front X d) :
    - p.value T = Nat.card p.Dots • z := by
  have hp := G.projCSP _ (Nat.zero_lt_succ d)
  have loc := p.locus G hx.toSP
  have hv := h.pull_hit hp.proper hx.proper p.f (h.projective_hit G res hd p.v)
  rw [map_neg, GAlg.Hom.map_pow, h.basic.pull_c hx.toSP hp.toSP] at hv
  exact h.unique G (G.integral hx hxd) (loc.good G hx hxd hd) hv (loc.hit G h hx.toSP hd hz)

variable [Palette K] [ProjectiveFacts K]

theorem oriented : T.Oriented := by
  intro X d hx hc
  have cx : CSP X := ⟨hx.toSP,hc⟩
  have hxd := hx.dim_eq (by infer_instance)
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨S⟩ := G.toForms.square_dim cx hxd
    have pd := h.basic.pd_zero S
    refine ⟨pd.bounds, LinearEquiv.ofBijective _ pd.orientation_bijective, fun p => ?_⟩
    have := S.zero rfl
    let : Unique p.Dots :=
      ⟨⟨(p.occupied hx inferInstance).some⟩, fun _ =>
        Subtype.ext ((cancel_mono (toBase X)).mp (by simp))⟩
    simpa [Front.value] using pd.orientation_pt
  · obtain ⟨bounds,z,tr,hz,ht⟩ := h.point_duality G res cx hxd hd
    refine ⟨bounds,tr.trans (LinearEquiv.neg R),fun p => ?_⟩
    change - tr (p.value T) = _
    rw [← map_neg, h.front_sign G res cx hxd hd hz, map_nsmul, ht, nsmul_eq_mul, mul_one]

theorem numerical [CharZero R] : T.Numerical :=
  Oriented.numerical (h.oriented G res) h.basic (h.bundles G.toForms G.toCones) dotted

end EtaleLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
