module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.NonProper
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Special
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Analytic
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Estimates
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

/-!
# Positivity of the leading coefficient

Compare log-L with the point counts of the total space, by linearizing
the determinant to the trace on each fiber. Smooth compactification and
weight estimates give two main terms for these counts. This shows we
can remove a strictly positive determinant (at z=1) so as to leave a
rational function of bounded ghosts. Its leading coefficient must be
positive by real exponentiation.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open FFPoly

variable {k : Type} [Field k] [Finite k]


private lemma product_estimate {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1)
    (S : Multiset ℂ) (h : ∀ α ∈ S, ‖α‖ ≤ r) :
    ‖(S.map (fun α => 1 - α)).prod - (1-S.sum)‖ ≤ 3 ^ S.card * r^2 := by
  induction S using Multiset.induction_on with
  | empty => simpa using sq_nonneg r
  | @cons a S ih =>
    have ha := h a (Multiset.mem_cons_self ..)
    have hs := fun z hz => h z (Multiset.mem_cons_of_mem (show z ∈ S from hz))
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons,pow_succ]
    let x := (S.map (fun α => 1 - α)).prod
    have h1 : ‖1-a‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith)
    have h2 : ‖S.sum‖ ≤ 3 ^ S.card * r :=
      (norm_sum_card S r hs).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).le) hr)
    rw [show (1-a)*x - (1-(a+S.sum)) = (1-a)*(x-(1-S.sum)) + a*S.sum by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul h1 (ih hs) (by positivity) (by positivity))
      (mul_le_mul ha h2 (by positivity) hr)).trans ?_
    exact le_of_eq (by ring)


private lemma fiber_estimate [FFPoly.Available] {S : Scheme.{0}} {A : AGp S}
    (hA : A.AbVar) {d : ℕ} (hd : ∀ y, A.alg.π.rdim y = d)
    (x : S.pt k) :
    |(Nat.card (A.pt x) : ℝ) / (Nat.card k : ℝ)^d -
      (1 - (tr (A.baseChange x.hom) : ℝ))| ≤ 3 ^ (2*d) * (Nat.card k : ℝ)⁻¹ := by
  let G := A.baseChange x.hom
  have hv : G.AbVar := hA.baseChange _
  have res := FFPoly.result hv.toGood
  have := hA.smooth
  have gd (y) : G.alg.π.rdim y = d :=
    (Scheme.Hom.rdim_baseChange (A.cart x.hom).alg.pb y).trans (hd _)
  have c := res.byCounts.count gd (RingHom.id k) 1 (pow_one _).symm
  have e : G.ratPt ≃ A.pt x := ((A.cart x.hom).pt (by apply Scheme.pt.ext; change Sp.map (RingHom.id _) ≫ _ = _; rw [Sp.map_id,Category.id_comp])).toEquiv
  simp only [pow_one, show Nat.card _ = _ from Nat.card_congr e] at c
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rw [← c, res.tr_eq, ← res.natDegree hv gd, ← FFPoly.card_roots]
  have hq : 1 ≤ (Nat.card k : ℝ) := by exact_mod_cast (@Nat.card_pos k _ _)
  let r := Real.sqrt (Nat.card k : ℝ)⁻¹
  have hr : r ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hq)
  have hp : r^2 = (Nat.card k : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  rw [← hp]
  exact product_estimate (Real.sqrt_nonneg _) hr _
    (fun _ h => Real.le_sqrt_of_sq_le (res.byCounts.bound _ h))


open Line

variable {p : ℕ} [Fact p.Prime] {A : AGp (Sp (La.G p))}

private lemma total_estimate [CharP k p] [FFPoly.Available]
    (hA : A.AbVar) {d : ℕ} (hd : ∀ y, A.alg.π.rdim y = d) :
    |(Nat.card (A.alg.X.pt k) : ℝ) / (Nat.card k : ℝ)^d -
      ((Nat.card k : ℝ) - 1 - traceSum A k)| ≤ 3 ^ (2*d) := by
  let S := Sp (La.G p)
  let t := j p ≫ (B p).π
  have : Finite (S.pt k) := (win p).finite_pt _
  let := Fintype.ofFinite (S.pt k)
  have (x : S.pt k) : Finite (A.pt x) := by
    have := finite_abs_pt (A.alg.π ≫ t) k
    exact Finite.of_injective _ (fun _ _ => Subtype.ext)
  have c : Nat.card (A.alg.X.pt k) = ∑ x : S.pt k, Nat.card (A.pt x) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv A.alg.π.pt).symm).trans
      (Nat.card_sigma (β:=fun x : S.pt k => A.pt x))
  let s := Sp.pt (ZMod.castHom (show p ∣ p from dvd_rfl) k)
  let e : (Gm (ZMod p)).pt s ≃ S.pt k :=
    Equiv.subtypeUnivEquiv (fun _ => Sp.ptEquiv.injective (Subsingleton.elim _ _))
  have b : (Nat.card k : ℝ) = Fintype.card (S.pt k) + 1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (e.symm.trans (Gm.ptEquiv s))]
    exact_mod_cast Nat.card_eq_card_units_add_one k

  have pos : (Nat.card k : ℝ) - 1 = ∑ _x : S.pt k, (1 : ℝ) := by rw [b]; simp
  rw [c, pos, Nat.cast_sum, Finset.sum_div,traceSum,finsum_eq_sum_of_fintype,
    Rat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun x _ => fiber_estimate hA hd x)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
  rw [div_le_iff₀ (by exact_mod_cast Nat.card_pos), b, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


private lemma line_geom : GeometricallyConnected (j p ≫ (B p).π) := by
  have : GeometricallyIrreducible (B p).π := by
    change GeometricallyIrreducible (ProjectiveLine.π _)
    unfold ProjectiveLine.π; infer_instance
  have : Surjective (j p ≫ (B p).π) := ⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩
  have : GeometricallyIrreducible (j p ≫ (B p).π) := by infer_instance
  constructor
  intro K _ y Z f g h
  have : IrreducibleSpace Z := this.geometrically_irreducibleSpace y f g h
  exact (inferInstance : ConnectedSpace Z)

public instance [Mu.Weil] [FFPoly.Available] [PicCore.PicVar] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness]
    [Resolution.Available] : GmSign where
  positive p hp A hA L hL r a hr := by
    let t := j p ≫ (B p).π
    have : GeometricallyConnected t := line_geom
    have : GeometricallyConnected (A.alg.π ≫ t) := by
      have := hA.geo
      have := hA.smooth
      exact GeometricallyConnected.comp ..
    have : IsQuasiProjective (A.alg.π ≫ t) := by
      have := hA.projective
      have := IsProjective.isQuasiProjective A.alg.π
      have := IsProjective.isQuasiProjective (B p).π
      have : QuasiCompact (j p) := QuasiCompact.of_comp _ (B p).π
      have : IsQuasiProjective t := IsQuasiProjective.comp_isImmersion ..
      infer_instance
    have := hA.smooth
    obtain ⟨d,hd⟩ := Correction.rdim hA.toGood

    have dx : SmoothOfRelativeDimension (d+1) (A.alg.π ≫ t) := by
      have hb := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp (B p).smoothDim
      refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => ?_⟩
      unfold t
      rw [Scheme.Hom.rdim_comp,hd,Scheme.Hom.rdim_comp,hb.2,(j p).rdim_of_etale,zero_add]
    let x : Sp (ZMod p) ⟶ Sp (La.G p) :=
      Sp.map (LaurentPolynomial.eval₂ (RingHom.id _) 1)
    obtain ⟨F,C,hF,pos,h⟩ := Correction.smooth_qp (A.alg.π ≫ t) (x ≫ A.zeroHom.hom) dx
    refine hr.pos_rat_mul F hF (C:=C+3^(2*d)+1) (by positivity) ?_
    intro n hn
    let k := GaloisField p n
    have b : Nat.card k = p ^ n := GaloisField.card _ _ hn.ne'
    have : Finite k := Nat.finite_of_card_ne_zero (by rw [b]; exact pow_ne_zero _ hp.out.ne_zero)
    have hu := abs_le.mp (h k n hn b)
    have hl := abs_le.mp (total_estimate (k:=k) hA hd)
    rw [hL n hn]
    change |((traceSum A k + F.ghost n : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_add,abs_le]
    constructor <;> linarith

end OAI.AlgebraicGeometry.FunctionFieldBSD
