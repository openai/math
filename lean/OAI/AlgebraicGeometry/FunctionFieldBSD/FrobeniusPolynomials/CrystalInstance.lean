module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.CDegree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Criterion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ModelSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.CrystalSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Witt
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomCart
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomVersch

/-!
# Trace comparison at a Witt-vector point
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer AGp Crystal

variable {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "π" => (WittVector.constantCoeff : W →+* k)

local notation "σ" => (WittVector.frobenius : W →+* W)

variable (p k) in
public lemma witt_test : GoodTest p W :=
  ⟨WC.of_complete ..,La.regular_witt p k⟩

variable (p k) in
public lemma witt_frob : FrobLift p σ := by
  intro x
  rw [← (La.reduction_witt p k).eq_iff,map_pow]
  exact WittVector.coeff_frobenius_charP p x 0

private lemma ext [Lift.ModelExists] [Lift.UVExists] {A : AGp (Sp k)} (a : A.AbVar) :
    ∃ U : A.UVE, Nonempty (Model p π U) := by
  obtain ⟨U⟩ := Lift.UVExists.nonempty a
  have t := witt_test p k
  have r := La.reduction_witt p k
  exact ⟨U, Lift.ModelExists.field Fact.out t.wc t.regular
    (DagFinite.of_finite_reduction t.wc π r.surjective (fun _ => r.eq_zero.mp)) r U⟩

-- As in La.aW_fixed
omit [Finite k] in
private lemma padic :
    ∃ i : ℤ_[p] →+* W, Function.Injective i ∧ ∀ x, σ x = x → ∃ y, i y = x := by
  let j : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let e := WittVector.equiv p
  refine ⟨(WittVector.map j).comp e.symm.toRingHom,
    (WittVector.map_injective _ j.injective).comp e.symm.injective, fun x h => ?_⟩
  have r (n : ℕ) : ∃ y, j y = x.coeff n :=
    (bot_le (a := j.fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr (by
      rw [← WittVector.coeff_frobenius_charP,h]))
  choose y hy using r
  refine ⟨e (WittVector.mk p y), ?_⟩
  change WittVector.map j (e.symm (e _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact WittVector.ext fun n => (WittVector.map_coeff ..).trans (hy n)

open Polynomial in
private lemma stable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J R) (B : Matrix J I R) (s : R →+* R)
    (h : (B*A).charpoly.map s = (B*A).charpoly) :
    (A*B).charpoly.map s = (A*B).charpoly := by
  have e := Matrix.charpoly_mul_comm' A B
  have g := congrArg (Polynomial.map s) e
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
    map_X,h,← e] at g
  exact (isRegular_X_pow _).left g

variable {R S : Type} [CommRing R] [CommRing S] {ρ : R →+* S}
    {A : AGp (Sp S)} {U : A.UVE} {m : Model p ρ U}
    {C : FamilyData}


/-- Pointwise simultaneous Verschiebung criterion. -/
@[expose] public def VCondition {r r' : S →+* k} (v : HomOver A r' A r) (q : ℕ) : Prop :=
  ∀ {Ω : Type} [Field Ω] (u : k →+* Ω) (x : A.atPt (u.comp r)),
  ∃ (φ : Ω →+* Ω) (y : A.atPt (u.comp r')),
    (∀ z, φ z = z ^ q) ∧ y.val = x.val.map φ ∧ v.pt u y = q • x

private lemma point {r : S →+* k} {v : HomOver A r A r} (hv : VCondition v (Nat.card k))
    {G : AGp (Sp k)} (a : Cart (Sp.map r) G A)
    {Ω : Type} [Field Ω] (u : k →+* Ω) (τ : Ω →+* Ω) (ht : ∀ z, (τ z)^Nat.card k = z)
    (x : G.pt (Sp.pt u)) :
    (v.toHom a a).pt _ x = Nat.card k • G.map τ (fixes_geo u τ ht) x := by
  let y := G.map τ (fixes_geo u τ ht) x
  obtain ⟨φ,z,hφ,hz,e⟩ := hv u (a.overPt u y)
  apply (a.overPt u).injective
  rw [HomOver.overPt_toHom,map_nsmul,← e]
  congr 1
  refine pt.ext ?_
  rw [hz]
  rw [Cart.overPt_eq, Cart.pt_val, Cart.pt_val]
  have e' : φ.comp τ = RingHom.id Ω := RingHom.ext fun w => (hφ _).trans (ht w)
  change _ = (a.alg.hom.pt (x.val.map τ)).map φ
  simp [e']

public theorem fibreTrace
    [Available] [Determinant] [IsogenyTheory] [AS] [Lift.ModelExists] [Lift.UVExists]
    (c : Comparison C p π) (x : m.Pt π) (v : HomOver A x.r A x.r)
    (hv : VCondition v (Nat.card k))
    (st : (c.map x x v).charpoly.map σ = (c.map x x v).charpoly) :
    (Nat.card k : FractionRing W) * tr (A.baseChange (Sp.map x.r)) =
      algebraMap W _ (c.map x x v).trace := by
  have := witt_charZero p k
  have := IsLocalHom.of_surjective π (La.reduction_witt p k).surjective
  let a := A.cart (Sp.map x.r)
  have ab := U.abVar.of_cart a
  obtain ⟨V,⟨n⟩⟩ := ext (p := p) ab
  let y := idPt n
  let B := c.map y x (v.comp a.toOver)
  let D := c.map x y a.fromOver
  have bd : B * D = c.map x x v := by
    calc
      B * D = c.map x x ((v.comp a.toOver).comp a.fromOver) :=
        (c.map_comp x y x a.fromOver (v.comp a.toOver)).symm
      _ = c.map x x (v.comp (a.toOver.comp a.fromOver)) :=
        congrArg (c.map x x) (HomOver.comp_assoc v a.toOver a.fromOver)
      _ = c.map x x v := congrArg (fun f => c.map x x (v.comp f)) a.toOver_fromOver
  have db : fieldRep n c (v.toHom a a) = D * B := by
    change c.map y y (((_ : HomOver _ (.id k) _ (.id k)).asHom).atOver (.id k)) = _
    rw [HomOver.asHom_atOver]
    exact c.map_comp _ x _ _ _
  rw [← bd] at st ⊢
  rw [Matrix.trace_mul_comm,← db]
  obtain ⟨i,hi,fix⟩ := padic (p := p) (k := k)
  refine criterion i hi σ ?_ fix _ (IsFractionRing.injective _ _) ab (field_card n C) _
    (field_div n c ext) _ (fun u => point hv a u) ?_
  · exact (WittVector.frobeniusEquiv p k).injective
  · rw [db]
    exact stable D B σ st

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

/-!
# Finite-field trace sum via the crystalline orbit product
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence AGp Crystal La

variable {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [Finite k] [CharP k p]

local notation "Wr" => WittVector p k
local notation "π" => (WittVector.constantCoeff : Wr →+* k)
local notation "σ" => (WittVector.frobenius : Wr →+* Wr)

variable {A : AGp (Sp (G p))} {U : A.UVE} (m : Model p (rGW p) U)

open LaurentPolynomial

variable (p) in
private def ev (a : kˣ) : G p →+* k :=
  eval₂ (ZMod.castHom (dvd_refl p) k) a


omit [Finite k] [CharP k p] in
private lemma coord_ext {j j' : G p →+* k} (h : j (T 1) = j' (T 1)) : j = j' := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X (R := ZMod p)))
    (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_)
  simpa only [RingHom.comp_apply,algebraMap_eq_toLaurent,Polynomial.toLaurent_X] using h

variable (p) in
omit [Finite k] in
private lemma ev_T (a : kˣ) : ev p a (T 1) = a := by rw [ev,eval₂_T,zpow_one]

private def evEquiv : kˣ ≃ (G p →+* k) where
  toFun := ev p
  invFun j := ((isUnit_T 1).map j).unit
  left_inv a := Units.ext (ev_T p a)
  right_inv _ := coord_ext (ev_T p _)

private def teich (a : kˣ) : m.Pt π :=
  ⟨GW.evalTeich p a, ev p a, RingHom.ext (GW.constantCoeff_evalTeich p a _)⟩

private lemma step (a : kˣ) :
    (fro p (CharP.cast_eq_zero k p)).comp (teich m a).r = (teich m (a^p)).r := by
  refine coord_ext ?_
  rw [RingHom.comp_apply,fro_apply]
  change ev p a _ ^ p = ev p _ _
  rw [ev_T,ev_T,Units.val_pow_eq_pow_val]

variable {C : FamilyData} (c : Comparison C p (WittVector.constantCoeff : WittVector p k →+* k))
local notation "V" => QCData.V (Package.toQCData (FamilyData.package C m)) (RingHom.id _) (σGW p)

private lemma realize_one (a : kˣ) :
    c.map (teich m (a^p)) (teich m a) (.versch A p _ (step m a)) =
    (V).map (GW.evalTeich p a) := by
  have e : (σ).comp (teich m a).s = (teich m a).s.comp (σGW p) :=
    RingHom.ext (GW.frob_evalTeich p a)
  have e' : (σ).comp (teich m a).s = (teich m (a^p)).s :=
    e.trans (RingHom.ext (GW.evalTeich_σ p a))
  have g : GoodTest p (GW p) := ⟨GW.wc p,GW.regular p⟩
  have w := ((C.package m).law.mapLaw g (witt_test p k) (teich m a).s (RingHom.comp_id _)).P_map
    (frob_σGW p) (witt_frob p k) e.symm
  rw [c.map_versch _ _ (witt_frob p k) e',QCData.V,QCData.V,Matrix.map_mul,map_E,← w]
  rfl

section

variable {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I (GW p))

private lemma orbit_succ (n : ℕ) (a : kˣ) :
    orbitProd M (n+1) a = orbitProd M n a * M.map (GW.evalTeich p (a^(p^n))) := by
  simp [orbitProd,List.range_succ]

private lemma orbit_shift (n : ℕ) (a : kˣ) :
    orbitProd M (n+1) a = M.map (GW.evalTeich p a) * (orbitProd M n a).map σ := by
  induction n with
  | zero =>
    rw [orbit_succ,pow_zero,pow_one,show orbitProd M 0 a = 1 from rfl,
      Matrix.map_one _ (map_zero _) (map_one _),one_mul,mul_one]
  | succ n ih =>
    conv_lhs => rw [orbit_succ,ih,mul_assoc]
    rw [orbit_succ,Matrix.map_mul,pow_succ,pow_mul]
    congr 2
    ext i j
    simp only [Matrix.map_apply,GW.frob_evalTeich,GW.evalTeich_σ]

private lemma fixed_orbit (n : ℕ) (a : kˣ) (e : a^(p^n) = a) :
    (orbitProd M n a).charpoly.map σ = (orbitProd M n a).charpoly := by
  rw [← Matrix.charpoly_map]
  cases n with
  | zero =>
    rw [show orbitProd M 0 a = 1 from rfl,Matrix.map_one _ (map_zero _) (map_one _)]
  | succ n =>
    conv_rhs => rw [orbit_shift]
    rw [orbit_succ, Matrix.map_mul, Matrix.charpoly_mul_comm]
    congr 2
    rw [pow_succ,pow_mul] at e
    ext i j
    simp only [Matrix.map_apply,GW.frob_evalTeich,GW.evalTeich_σ,e]

end

private lemma realize (a : kˣ) (n : ℕ) (b : kˣ) (e : a^(p^n) = b) :
    ∃ v : HomOver A (teich m b).r A (teich m a).r, VCondition v (p^n) ∧
      c.map (teich m b) (teich m a) v = orbitProd V n a := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero,pow_one] at e
    subst b
    rw [pow_zero]
    refine ⟨.id _ _, ?_, c.map_id _⟩
    intro Ω _ u x
    exact ⟨RingHom.id _,x,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [pow_succ,pow_mul] at e
    subst b
    let b := a^(p^n)
    obtain ⟨v,hv,ev⟩ := ih b rfl
    let F := HomOver.fr A p _ (step m b)
    let g := HomOver.versch A p _ (step m b)
    refine ⟨v.comp g, ?_, ?_⟩
    · intro Ω _ u x
      obtain ⟨φ,y,hφ,hy,he⟩ := hv u x
      refine ⟨(fro p (fro_char u (CharP.cast_eq_zero k p))).comp φ,F.pt u y,
        fun _ => by rw [RingHom.comp_apply,fro_apply,hφ,pow_succ,pow_mul], ?_, ?_⟩
      · rw [← Scheme.pt.map_map,← hy]; rfl
      · have := U.abVar.smooth
        have h : g.pt u (F.pt u y) = p • y := by
          change (g.comp F).pt u y = _
          rw [HomOver.versch_fr]; rfl
        change v.pt u (g.pt u (F.pt u y)) = _
        rw [h,map_nsmul,he,← mul_smul,pow_succ']
    · rw [c.map_comp _ (teich m b),ev,realize_one,orbit_succ]

public instance instCrystalTrace [Available] [Determinant] [IsogenyTheory] [AS]
    [Lift.ModelExists] [Lift.UVExists] : CrystalTrace := by
  constructor
  intro _ q _ _ _ m K _ _ _ _ d h
  have := witt_charZero q K
  let s : Kˣ ≃ (Sp (G q)).pt K := evEquiv.trans Sp.ptEquiv.symm
  rw [← Nat.cast_pow, ← h, traceSum, ← finsum_comp_equiv s, finsum_eq_sum_of_fintype,
    Rat.cast_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : a^(q^d) = a := by
    let _ := Fintype.ofFinite K
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,← h,Nat.card_eq_fintype_card,FiniteField.pow_card]
  let c := Theory.comparison (witt_test q K) (La.reduction_witt q K)
  obtain ⟨v,hv,ev⟩ := realize m c a d a e
  have t := fibreTrace c (teich m a) v (h.symm ▸ hv)
    (by rw [ev]; exact fixed_orbit _ d a e)
  rw [ev] at t
  exact t

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
