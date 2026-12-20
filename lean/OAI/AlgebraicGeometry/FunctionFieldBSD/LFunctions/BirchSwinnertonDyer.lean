module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.KatoTrihan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.KT
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.MWSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec

import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Euler
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Continue
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.RegAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Birch and Swinnerton-Dyer, conclusion

* Apply the one-primary result and the incomplete Kato–Trihan formula.
* Restore the local factors at the omitted places; their special values
  enter the formula via the local volumes.
* Complete the calculation and account for all finiteness assertions.
-/

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Polynomial

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.BSD
variable {B : Base}

section Finiteness

private theorem finiteCoh {M : B.X.Mod} (h : M.FP) : FiniteCoh B M :=
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  ⟨fun _ => h.finite_H B.π _, fun i hi => M.H_vanish (d:=1) (by
    rw [← Scheme.topologicalKrullDim_eq, B.dim, Nat.cast_one]) (by omega)⟩

variable {A D : AGp (Sp B.K)}

private theorem polys [LocalFactors] (h : A.AbVar) :
    ∃! P, LocalPolynomials B A P := by
  have u := LocalFactors.exists_unique B A h
  choose P hP using fun v => (u v).exists
  exact ⟨P, hP, fun _ hQ => funext (fun v => (u v).unique (hQ v) (hP v))⟩

private theorem reg {h : A.ratPt →+ D.ratPt →+ ℚ} {d : ℚ} (hd : IsRegulator h d) (r : ℝ) :
    Regulator B A D h r ↔ r = (Real.log B.p)^(rank B A) * d := by
  have e (n : ℕ) (x : Fin n → A.ratPt) (y : Fin n → D.ratPt)
      (hx : BasisMod x) (hy : BasisMod y) :
      |(Matrix.of (fun i j => Real.log B.p * (h (x i) (y j) : ℝ))).det| =
        (Real.log B.p)^(rank B A) * d := by
    let M := Matrix.of fun i j => h (x i) (y j)
    change |(Real.log B.p • (Rat.castHom ℝ).mapMatrix M).det| = _
    rw [Matrix.det_smul, ← RingHom.map_det, ← hd.det hx hy, rank, hx.finrank,
      abs_mul, abs_of_pos (pow_pos (log_pos B) _), Rat.cast_abs]
    rfl
  constructor
  · rintro ⟨n, x, y, hx, hy, rfl⟩
    exact e _ _ _ hx hy
  · rintro rfl
    obtain ⟨n, x, y, hx, hy, -⟩ := hd
    exact ⟨n, x, y, hx, hy, (e _ _ _ hx hy).symm⟩

private theorem heights [MWPackage] {bie : A.Bi D} (dual : A.IsDual D bie) :
    Heights B A D bie := by
  have hh := MWPackage.height B A D bie dual
  refine ⟨?_, MWPackage.witness B A D bie dual, hh, fun h hgt => ?_⟩
  · obtain ⟨h, hgt⟩ := hh.exists
    obtain ⟨_, hr, -⟩ := MWPackage.regulator B A D bie dual h hgt
    exact hr.rank_eq
  · obtain ⟨_, hr, -⟩ := MWPackage.regulator B A D bie dual h hgt
    exact ⟨_, (reg hr _).mpr rfl, fun r => (reg hr r).mp⟩

end Finiteness

variable {w : Window B} {P : B.V → ℚ[X]}

private def unitValue (w : Window B) (P : B.V → ℚ[X]) :=
  ∏ v ∈ w.ends, (P v).eval 1

open PolyFrac in
private theorem complete [FFPoly.Available]
    {A : AGp w.U} (h : A.AbVar)
    (hz : ∀ v, (P v).eval 0 = 1)
    (hu : unitValue w P ≠ 0)
    (hp : ∀ v : w.Inner, P v.val = (FFPoly.poly (A.baseChange (w.innerPt v).hom)).reverse)
    {L : PolyFrac ℚ} (hL : IsL B.p A L) {r : ℤ} {a : ℚ} (ha : L.IsLead r a) :
    ∃ F, Germ B P F ∧ F.IsLead r (a / unitValue w P) := by
  let R := ∏ v ∈ w.ends, (P v).comp (X ^ v.deg)
  have e0 : R.eval 0 = 1 := by
    unfold R; rw [eval_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [eval_comp, eval_pow, eval_X,
      zero_pow v.deg_pos.ne', hz])
  let Q : PolyFrac ℚ := ⟨1, R, eval_one, e0⟩
  have e1 : Q.eval 1 = (unitValue w P)⁻¹ := by
    simp [PolyFrac.eval, Q, R, eval_prod, eval_comp, unitValue]
  have lead := ha.mul (Q.lead_of_nonzero (e1.trans_ne <| inv_ne_zero hu))
  rw [e1, ← div_eq_mul_inv, add_zero] at lead
  refine ⟨L*Q, ?_, lead⟩
  filter_upwards [Euler.incomplete A h P hp L hL] with z prod
  let i := algebraMap ℚ ℂ
  have e : ((L * Q).map i).eval z =
      (L.map i).eval z * ∏ v ∈ w.ends, ((P v).map i |>.eval (z ^ v.deg))⁻¹ := by
    rw [PolyFrac.eval, num_map, den_map, num_mul, den_mul, Polynomial.map_mul,
      Polynomial.map_mul, eval_mul, eval_mul, mul_div_mul_comm]
    simp [Q, R, Polynomial.map_prod, eval_prod, Polynomial.map_comp, eval_comp, PolyFrac.eval]
  rw [e]
  refine HasProd.compl_mul (s:=w.ends) prod ?_
  rw [← Finset.prod_attach]
  exact hasProd_fintype _

section Local
variable (f : Family w)
variable (hf : ∀ v, LocalFactorFacts B f.N v (P v))
include hf

private theorem unit_ne : unitValue w P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun v _ => (hf v).pos.ne')

open CategoryTheory in
private theorem good (v : w.Inner) :
    P v.val = (FFPoly.poly (f.A.baseChange (w.innerPt v).hom)).reverse ∧
    componentNumber f.N.G v.val.x = 1 := by
  have e : (w.innerPt v).hom ≫ w.j = v.val.pt.hom :=
    congrArg Scheme.pt.hom (w.inner_lift v)
  exact (hf v.val).good (((f.A.cart _).comp f.aU).cast e)
    (f.dual.left.baseChange _).toGood

private theorem fin : Finiteness B _ f.N where
  lie := finiteCoh f.N.G.vb_lieBundle.fp
  components v := (hf v).components
  support := w.ends.finite_toSet.subset fun v hv => by
    by_contra hi
    exact hv (good f hf ⟨v, hi⟩).2

private theorem scale (d : ℚ) :
    ((f.leading d / unitValue w P : ℚ) : ℝ) * (Real.log B.p)^(rank B f.Aη) =
      formula B f.Aη f.Dη f.N ((Real.log B.p)^(rank B f.Aη) * d) := by
  have vol : B.volume f.N.G w.ends =
      (B.q : ℚ) ^ (B.lieEuler f.N.G) *
        (unitValue w P * ∏ v ∈ w.ends, (componentNumber f.N.G v.x : ℚ)) := by
    simp_rw [Base.volume, fun v => (hf v).volume, Finset.prod_mul_distrib, unitValue]
  rw [Family.leading, vol, formula, finprod_eq_prod_of_mulSupport_subset _ (s:=w.ends)]
  · rw [mul_comm (unitValue w P), ← mul_assoc, ← mul_assoc, mul_div_right_comm,
      mul_div_cancel_right₀ _ (unit_ne f hf)]
    push_cast
    ring
  · intro v hv
    by_contra hi
    apply hv
    change (componentNumber _ v.x : ℝ) = 1
    exact_mod_cast (good f hf ⟨v, hi⟩).2

end Local

private structure Results (A D : AGp (Sp B.K)) (bie : A.Bi D)
    (N : NeronModel B.η.hom A) (P : B.V → ℚ[X]) : Prop where
  sha : Finite (B.Sha A)
  finiteness : Finiteness B A N
  rational : ∃ Q R, Continuation B P Q R
  leading :
    ∀ h, IsHeight B A D bie h →
    ∀ reg, Regulator B A D h reg →
    ∀ Q R, Continuation B P Q R →
    Leading (lValue B Q R) (rank B A) (formula B A D N reg : ℂ)

private def OnePrimary (A : AGp (Sp B.K)) : Prop :=
  ∃ ℓ : ℕ, ℓ.Prime ∧ Finite (AddCommGroup.primaryComponent (B.Sha A) ℓ)

section KT
variable [LocalFactors] [FFPoly.Available] [MWPackage]

private theorem family (f : Family w) (kt : f.KT)
    (one : OnePrimary f.Aη)
    (hp : LocalPolynomials B f.Aη P) :
    Results f.Aη f.Dη f.Pη f.N P := by
  have av := f.isDual.left
  have hf (v) := LocalFactors.facts B av f.N v (hp v)
  have heights := MWPackage.height B _ _ _ f.isDual
  obtain ⟨h, hgt⟩ := heights.exists
  obtain ⟨d, hd, pos⟩ := MWPackage.regulator B _ _ _ f.isDual h hgt
  obtain ⟨sha, L, hL, ha⟩ := kt one (MWPackage.finite B _ av)
    (MWPackage.finite B _ f.isDual.right) h hgt d hd pos
  obtain ⟨F, germ, lead⟩ := complete f.dual.left (fun v => (hf v).at_zero)
    (unit_ne f hf) (fun v => (good f hf v).1) hL ha
  refine ⟨sha, fin f hf, germ.continuation, ?_⟩
  intro h' hh r hr Q R cont
  rw [heights.unique hh hgt] at hr
  rw [(reg hd r).mp hr, ← scale f hf, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast]
  exact germ.leading cont lead

variable [Neron] [SpreadKT]

private theorem spread {A D : AGp (Sp B.K)} {bie : A.Bi D} (one : OnePrimary A)
    (dual : A.IsDual D bie)
    (N : NeronModel B.η.hom A) (hp : LocalPolynomials B A P) :
    Results A D bie N P := by
  obtain ⟨M⟩ := Neron.exists_model B _ dual.right
  exact SpreadKT.spread B (fun A D bie N _ =>
      OnePrimary A → LocalPolynomials B A P → Results A D bie N P)
    (fun _ f => family f) A D bie dual N M one hp

/-- Kato–Trihan step: given one-primary finiteness. -/
private theorem claim [AGp.DualTheory] (A : AGp (Sp B.K)) (av : A.AbVar)
    (one : OnePrimary A) :
    Claim B A := by
  obtain ⟨D, bie, dual⟩ := AGp.DualTheory.exists_dual av
  obtain ⟨N⟩ := Neron.exists_model B A av
  obtain ⟨P, hp⟩ := (polys av).exists
  have mw := MWPackage.finite B A av
  exact
    { sha := (spread one dual N hp).sha
      mw := mw
      torsion := (torOrd_pos _).ne'
      dual := ⟨D, bie, dual⟩
      heights := fun _ _ d => heights d
      neron := ⟨N⟩
      finiteness := fun M => (spread one dual M hp).finiteness
      polynomials := polys av
      rational := fun _ h => (spread one dual N h).rational
      leading := fun _ _ d h hh r hr _ p _ _ cont M =>
        (spread one d M p).leading h hh r hr _ _ cont }

public instance [AGp.DualTheory] : KatoTrihan where
  bsd _ := claim

end KT

public instance theoremA [KatoTrihan] [MinSha] : TheoremA where
  coverage _ _ X _ _ _ := AGp.covered X
  lines _ L := finiteCoh L.fp
  bsd B A h := by
    obtain ⟨ℓ, prime, -, fin⟩ := MinSha.finite B A h
    exact KatoTrihan.bsd B A h ⟨ℓ, prime, fin⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.BSD
