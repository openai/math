module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Surface.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Apply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Results
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CasselsElliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# The specified scene; the geometric, arithmetic and height results
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Common BSDSpec BSDSpec.Abelian
open scoped Classical

namespace Intersection

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
variable {s : BaseField K} (t : Intersection s M)

theorem fields : BSDSpec.Surface.Fields s.b t.α where
  generates := by
    obtain ⟨p,h⟩ := t.power
    rw [← h]
    exact IntermediateField.adjoin_eq_top_of_algebra _ _ p.adjoin_gen_eq_top
  pos := ⟨_, s.pos_b_pos, t.card_pos⟩
  neg := ⟨_, s.neg_b_neg, t.card_neg⟩
  discr := by rw [t.discr_value]; norm_num

open Cubic

def cubicChart (W : WeierstrassCurve K) [W.IsElliptic] : (ec W).spec.CubicChart W where
  equiv F _ _ := (ofPt W _).symm
  natural g x := (ofPt W _).symm_apply_eq.mpr (by
    rw [← map_ofPt]
    exact congrArg ((grp W).map g.toRingHom g.comp_algebraMap)
      ((ofPt W _).apply_symm_apply x).symm)

def scene : BSDSpec.Surface.Scene s.b t.α where
  E := s.E.spec
  chart := cubicChart s.er.W
  D := s.D.spec
  chartD := cubicChart s.dr.W
  P := t.P
  coord := ⟨_, ofPt_symm_aff ..⟩

theorem B : t.scene.B = (s.B M).spec :=
  s.E.toAV.spec_traceKernel M

omit [NumberField K] in
private theorem not_geo {X Y : GS K} (h : ¬ X.GeomIsogenous Y) :
    ¬ X.spec.GeomIsogenous Y.spec :=
  mt (Points.spec_geomIsogenous_iff ..).mp h

omit [NumberField K] in
private theorem scalar_of {X : GS K} (h : Scalar X) :
    BSDSpec.Surface.Scalar X.spec := by
  intro f
  obtain ⟨n,hn⟩ := h (Points.homEquiv _ _ f)
  exact ⟨n,fun i x => congr($(hn).app i x)⟩

theorem scene_geometry : t.scene.Geometry where
  twist := s.twist
  nonCM := s.noncm
  conjugate σ hσ := not_geo (s.conjugate σ hσ)
  foreign _ h := not_geo (s.foreign h.av.toGS)
  simpleA := scalar_of t.geometry.1
  simpleB := by rw [t.B]; exact scalar_of t.geometry.2.1
  unrelated := by rw [t.B]; exact not_geo t.geometry.2.2

omit [NumberField M] in
theorem scene_shape : t.scene.Shape s.T :=
  ⟨_, s.neg_b_neg, s.rectangle⟩

/-! ## Height -/

open P6.Star

def H : ℝ := (s.EM M).pairing t.P t.P

private theorem naive (Q : s.E.pts M) :
    t.scene.naive Q = Height.logHeight₁ (x Q) := by
  unfold BSDSpec.Surface.Scene.naive
  rcases aff_or_zero _ _ Q with ⟨a,b,h,rfl⟩ | rfl
  · have k : t.scene.chart.equiv M (aff s.er.W _ a b h) = .some a b _ :=
      ofPt_symm_aff _ _ _
    rw [k, x_aff]
  · erw [map_zero (t.scene.chart.equiv M), x_zero]
    exact Height.logHeight₁_zero.symm

theorem height : t.scene.HasHeight t.H := by
  change Filter.Tendsto (fun n : ℕ => t.scene.naive ((2^n : ℕ) • t.P) / _) _ _
  simp_rw [t.naive]
  exact Comparator.Elliptic.logHeight₁_tendsto (s.emr M).W t.P

section

open Submodule

variable {G : Type} [AddCommGroup G]

/-- In rank one the index modulo torsion is the absolute coordinate.
The square thus relates heights. -/
private theorem index_square (h : G →ₗ[ℤ] G →ₗ[ℤ] ℝ)
    (p : G) (hp : ∀ z, p - 2 • z ∉ torsion ℤ G)
    {q : Fin 1 → G} (hq : IsMWBasis q) :
    let m := (AddSubgroup.zmultiples p ⊔ (torsion ℤ G).toAddSubgroup).index
    Odd m ∧ h p p = m^2 * h (q 0) (q 0) := by
  let e := hq.basis.equivFun.trans (LinearEquiv.funUnique _ _ _)
  let j : G →+ ℤ := (e.toLinearMap.comp (torsion ℤ G).mkQ).toAddMonoidHom
  have surj : Function.Surjective j := e.surjective.comp (mkQ_surjective _)
  have ker (z) : j z = 0 ↔ z ∈ torsion ℤ G :=
    (map_eq_zero_iff e e.injective).trans (Submodule.Quotient.mk_eq_zero _)
  have jq : j (q 0) = 1 := by
    change hq.basis.equivFun ((torsion ℤ G).mkQ (q 0)) 0 = 1
    rw [← hq.basis_apply, Module.Basis.equivFun_self, ite_eq_left rfl]
  have ind := (AddSubgroup.zmultiples p).index_map j
  rw [j.map_zmultiples, Int.index_zmultiples, j.range_eq_top_of_surjective surj,
    AddSubgroup.index_top, mul_one,
    show j.ker = (torsion ℤ G).toAddSubgroup by ext z; exact ker z] at ind

  rw [← ind]
  constructor
  · rw [Int.natAbs_odd, ← Int.not_even_iff_odd]
    rintro ⟨n,hn⟩
    obtain ⟨z,hz⟩ := surj n
    exact hp z ((ker _).mp (by rw [two_smul, map_sub, map_add, hn, hz, sub_self]))
  · let w := j p • q 0
    have e0 : j (p - w) = 0 := by simp [w, jq]
    obtain ⟨⟨n,hn⟩,h0⟩ := (mem_torsion_iff ..).mp ((ker _).mp e0)
    change n • (p-w) = 0 at h0
    have he := sub_eq_zero.mp (smul_sub n p w ▸ h0)
    have t := congrArg (fun x => h x x) he
    simp only [map_zsmul, LinearMap.smul_apply] at t
    have ne := nonZeroDivisors.ne_zero hn
    have hit : h p p = h w w := smul_right_injective _ ne (smul_right_injective _ ne t)
    rw [hit]
    simp only [w, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Nat.cast_natAbs,
      Int.cast_abs, sq_abs]
    ring

end

theorem index_reg [Places M] :
    Odd t.scene.m ∧ t.H = t.scene.m^2 * (s.EM M).regulator := by
  obtain ⟨q,hq⟩ := (s.EM M).exists_isMWBasis_of_rank t.rankEM
  rw [(s.EM M).regulator_eq_det hq, Matrix.det_fin_one]
  exact index_square (s.EM M).pairing t.P t.primitive hq

theorem H_pos [Places M] : 0 < t.H := by
  rw [t.index_reg.2]
  exact mul_pos (pow_pos (by exact_mod_cast t.index_reg.1.pos) _) (s.EM M).regulator_pos

private theorem parity_of [Places K] (E : EC K)
    (hc : E.torsCount = 4) (hu : ∀ c : E.Sha, 2 • c = 0 → c = 0) :
    BSDSpec.Surface.Parity E.spec where
  torsion := hc
  sha := by
    obtain ⟨n,hn⟩ := E.square_sha_of_dim_one E.dim_eq_one
    refine ⟨n,?_,E.spec_shaOrder.trans <| by rw [hn, sq]⟩
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro he
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2
      (show 2 ∣ Nat.card E.Sha by rw [hn]; exact dvd_mul_of_dvd_left he _)
    rw [hu x (hx ▸ addOrderOf_nsmul_eq_zero _), addOrderOf_zero] at hx
    contradiction

theorem numbers [Places K] [Places M] : t.scene.Numbers where
  e := parity_of _ s.torsCount_E s.shaE
  em := parity_of _ t.torsCount_EM t.shaEM
  d := parity_of _ s.torsCount_D s.shaD
  infinite := by
    intro h
    obtain ⟨n,hn,he⟩ := h.exists_nsmul_eq_zero
    refine t.non_torsion ((Submodule.mem_torsion_iff _).mpr
      ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩)
    change (n : ℤ) • t.P = 0
    rw [natCast_zsmul]
    exact he
  odd := t.index_reg.1

/-! ## Arithmetic ratios -/

variable [Places K]

private theorem b_formula (E : EC K) (ht : (∏ᶠ v, E.tamagawa v) = 2) (hf : E.torsCount = 4) :
    E.B = E.period * E.regulator * E.spec.shaOrder / 8 := by
  rw [E.spec_shaOrder, AV.B, E.dual_torsCount, ht, hf]
  push_cast
  ring

theorem reg_zero (E : EC K) (hr : E.rank = 0) : E.regulator = 1 := by
  obtain ⟨_,hq⟩ := E.exists_isMWBasis_of_rank hr
  rw [E.regulator_eq_det hq, Matrix.det_isEmpty]

theorem sha_pos (E : AV K) : (0:ℝ) < E.spec.shaOrder := by
  rw [E.spec_shaOrder]
  exact Nat.cast_pos.mpr Nat.card_pos

variable (s) in
theorem b_twist (ex : Exact K) :
    s.D.B / s.E.B = s.T * (s.D.spec.shaOrder / (s.E.spec.shaOrder : ℝ)) := by
  have := sha_pos s.E.toAV
  rw [div_eq_iff s.E.B_pos.ne', b_formula _ s.tam_E s.torsCount_E, b_formula _ s.tam_D s.torsCount_D,
    reg_zero _ s.rankE, reg_zero _ s.rankD, s.period_D ex]
  field_simp

theorem b_ratio [Places M] (ex : Exact K) (ex' : Exact M) :
    (s.EM M).B / (t.H * s.E.B^3) = (32*s.T / Real.sqrt 367) *
      (((s.EM M).spec.shaOrder : ℝ) / (t.scene.m^2 * (s.E.spec.shaOrder : ℝ)^3)) := by
  have : (0:ℝ) < t.scene.m := by exact_mod_cast t.index_reg.1.pos
  have := sha_pos s.E.toAV
  have per : (s.EM M).period = (s.E.period^3 * (s.T / 2)) / Real.sqrt 367 := by
    rw [eq_div_iff (by positivity), mul_comm, t.period_EM ex ex']
  rw [div_eq_iff (mul_ne_zero t.H_pos.ne' (pow_ne_zero _ s.E.B_pos.ne')),
    b_formula _ s.tam_E s.torsCount_E, b_formula _ t.tam_EM t.torsCount_EM,
    reg_zero _ s.rankE, t.index_reg.2, per]
  field_simp
  ring

end Intersection
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
