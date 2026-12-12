module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Independence
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Conjugacy

/-!
# Spin and cyclotomic transport

Using the conjugacy limit for inertia. Compare HodgeMetric.MarkingPaths and HodgeMetric.Cyclotomic;
similar nilLog continuity argument.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

open Tangent Jacobi.Dyadic Arith.Local

section

variable {v w : r.Star.Pt} {b d : B.dom}
  (u : B.π b = r.L.big (r.proj.pt v)) (m : B.π d = r.L.big (r.proj.pt w))

lemma markedTransport_one : r.markedTransport u u (.refl _) = 1 :=
  let h := r.markedTransport_trans u u u (.refl _) (.refl _)
  mul_left_cancel ((by rw [← h,Site.FPath.refl_trans,mul_one]) : r.markedTransport u u (.refl _) * _ = _)

lemma markedTransport_symm (p) : r.markedTransport m u (Site.FPath.symm p) = (r.markedTransport u m p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← r.markedTransport_trans,Site.FPath.trans_symm,markedTransport_one]

lemma markedTransport_pow (p : r.Star.H.Route v v) (n : ℕ) :
    r.markedTransport u u (p^n) = r.markedTransport u u p ^ n :=
  let f : r.Star.H.Route v v →* group B.P :=
    ⟨⟨r.markedTransport u u,r.markedTransport_one u⟩,fun p q => r.markedTransport_trans u u u q p⟩
  map_pow f p n
end

variable [Current]

lemma spin {x} {a : r.Thread x} (t : a.Tuned) :
    emb _ (r.markedTransport a.hit a.hit (r.edge.inertia a.runs)) = (sng.I (sng.n 1))⁻¹ := by
  have e := r.markedTransport_dock a.hit a.turn.hit rfl sng.insert rfl
  erw [Hall.dock_rfl] at e
  apply eq_inv_of_mul_eq_one_right
  erw [← e, ← map_mul, ← markedTransport_trans, Site.FPath.trans_refl, Tangent.Edge.inertia]
  erw [Tangent.Edge.up_congr _ _ a.runs a.turn.runs rfl a.ray_turn.symm]
  change emb _ (a.fare a.turn (.refl _)) = 1
  rw [← r.ticket_eq t t.turn,r.ticket_one,map_one]

-- Cyclometric lemma (cf. HodgeMetric.Cyclotomic).
omit [DomainLaws] [PureDomainLaws] [Current] in
private lemma turnLimit {n : Type} [Fintype n] [DecidableEq n] (U : Stream n)
    (a b : GL n ℚ_[2]) (g : GL n ℂ)
    (k : ℕ → ℕ) {v : ℚ_[2]}
    (ha : dmap a = U.f (-1))
    (hb : dmap b = g * U.f (-1) * g⁻¹)
    (lim : Tendsto (fun i => a ^ k i) atTop (𝓝 b))
    (hk : Tendsto (fun i => (k i : ℚ_[2])) atTop (𝓝 v))
    (z : ℂ) :
    g * U.f z * g⁻¹ = U.f (stdEmb 2 v * z) := by
  have np (i : ℕ) : dmap (a^i) = U.f (-i) := by
    induction i with
    | zero => simp [U.zero]
    | succ i h => rw [pow_succ,map_mul,h,ha,Nat.cast_succ,neg_add,U.add]
  have smul (v : ℚ_[2]) (M : Matrix n n ℚ_[2]) :
      (v • M).map (stdEmb 2) = stdEmb 2 v • M.map (stdEmb 2) := Matrix.ext
        fun i j => map_mul (stdEmb 2) v (M i j)
  have powL (i : ℕ) : nilLog (a^i) = (i : ℚ_[2]) • nilLog a := by
    apply Matrix.map_injective (stdEmb 2).injective
    beta_reduce
    rw [smul,
        ← nilLog_map, ← nilLog_map]
    rw [np,ha,U.log,U.log,map_natCast,smul_smul,mul_neg_one]
  have ct : Continuous (nilLog (n := n) (K := ℚ_[2])) := by unfold nilLog; fun_prop
  have e : nilLog b = v • nilLog a :=
    tendsto_nhds_unique (ct.continuousAt.tendsto.comp lim)
      ((hk.smul_const (nilLog a)).congr fun i => (powL _).symm)
  have E := congrArg (fun M => M.map (stdEmb 2)) e
  rw [smul, ← nilLog_map, ← nilLog_map, hb, ha, nilLog_conj, U.log,
    mul_smul_comm,smul_mul_assoc,neg_one_smul,neg_one_smul,smul_neg,neg_inj] at E
  rw [← nilExp_nilLog ((U.unip z).conj g), ← U.nil_exp (stdEmb 2 v * z),
    nilLog_conj,U.log,mul_smul_comm,smul_mul_assoc,E,smul_smul,mul_comm z]

/-- Scalar action on the central direction. -/
lemma scale (x y p z) :
    let b := emb _ (r.ticket x y p)
    b * sng.I (sng.n z) * b⁻¹ = sng.I (sng.n (stdEmb 2 (r.X.H.chi 2 p).val * z)) := by
  let a := r.wire x
  let d := r.wire y
  let H := r.Star.H
  let u : H.Route (a.v 1) (d.v 1) := r.edge.up a.runs d.runs p
  let i : H.Route (a.v 1) (a.v 1) := r.edge.inertia a.runs
  let j : H.Route (d.v 1) (d.v 1) := r.edge.inertia d.runs
  let q := u.symm.trans (i.trans u)
  let t := r.markedTransport d.hit d.hit
  obtain ⟨k,n,lim⟩ := Edge.conjugate_inertia 2 (H := r.X.H) (J := H) a.runs d.runs p
  have L : Tendsto (fun l => t j ^ k l) atTop (𝓝 (t q)) :=
    ((r.continuous_markedTransport d.hit d.hit).continuousAt.tendsto.comp
      (show Tendsto (fun l => j ^ k l) atTop (𝓝 q) from lim)).congr fun _ =>
      r.markedTransport_pow d.hit _ _
  refine Subtype.ext (turnLimit sng.E (t j).val (t q).val _ k ?_ ?_
    (continuous_subtype_val.continuousAt.tendsto.comp L) ?_ z)

  · rw [Stream.neg]
    exact congrArg Subtype.val (r.spin (r.tuned y))
  · let b := emb _ (r.ticket x y p)
    have e : emb _ (t q) = b * (sng.I (sng.n 1))⁻¹ * b⁻¹ := by
      rw [← r.spin (r.tuned x)]
      unfold t q
      rw [r.markedTransport_trans _ a.hit,r.markedTransport_trans _ a.hit,r.markedTransport_symm,map_mul,map_mul,map_inv]
      rfl
    rw [Stream.neg]
    exact congrArg Subtype.val e
  · exact ((continuous_subtype_val.tendsto _).comp n).congr fun l => PadicInt.coe_natCast _

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
