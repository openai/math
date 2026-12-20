module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Affine
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.GW
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Compare
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Applying the affine trace identity to weak Laurent coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer La

variable {p : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [CharP k p] [Finite k]

private lemma orth [Fintype kˣ] (j : ℤ) :
    ∑ a : kˣ, ((teichU p a ^ j : (WittVector p k)ˣ) : WittVector p k) =
      if (Nat.card k : ℤ)-1 ∣ j then (Nat.card k : WittVector p k)-1 else 0 := by
  classical
  let t : kˣ →* (WittVector p k)ˣ := Units.map (WittVector.teichmuller p)
  let f := (Units.coeHom _).comp ((zpowGroupHom j).comp t)
  have inj : Function.Injective t := by
    intro a b e
    apply Units.ext
    exact (WittVector.teichmuller_coeff_zero p a.val).symm.trans
      ((congrArg (fun u : (WittVector p k)ˣ => u.val.coeff 0) e).trans
        (WittVector.teichmuller_coeff_zero p b.val))
  have one : f = 1 ↔ (Nat.card kˣ : ℤ) ∣ j := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=kˣ)
      rw [← ha,orderOf_dvd_iff_zpow_eq_one]
      apply inj
      rw [map_zpow,map_one]
      exact Units.ext (DFunLike.congr_fun h a)
    · intro h
      ext a : 1
      have ha := orderOf_dvd_iff_zpow_eq_one.mp
        ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard a)).trans h)
      change ((t a ^ j : (WittVector p k)ˣ):WittVector p k) = 1
      rw [← map_zpow,ha,map_one]; rfl
  rw [Nat.card_units,Nat.cast_sub Nat.card_pos,Nat.cast_one] at one
  refine (sum_hom_units f).trans ?_
  simp only [one, ← Nat.card_eq_fintype_card, Nat.card_units,
    Nat.cast_ite, Nat.cast_sub Nat.card_pos, Nat.cast_one,Nat.cast_zero]

omit [Finite k] in
private lemma lift : ∃ f : ℚ_[p] →+* FractionRing (WittVector p k),
    ∀ x : ℤ_[p], f x = algebraMap _ _ (zWitt p k x) := by
  let g := (algebraMap _ (FractionRing (WittVector p k))).comp (zWitt p k)
  have h : Function.Injective g := by
    dsimp only [g,zWitt]
    rw [RingHom.coe_comp,RingHom.coe_comp]
    exact (IsFractionRing.injective _ _).comp
      ((WittVector.map_injective _ (RingHom.injective _)).comp (WittVector.equiv p).symm.injective)
  exact ⟨IsFractionRing.lift h,fun x => IsFractionRing.lift_algebraMap (K:=ℚ_[p]) h x⟩

omit [Finite k] in
private lemma contract (f : ℚ_[p] →+* FractionRing (WittVector p k))
    (hf : ∀ x : ℤ_[p], f x = algebraMap _ _ (zWitt p k x))
    {x : ℚ_[p]} (n : ℕ) (y : WittVector p k) (hy : f x = algebraMap _ _ y)
    (dvd : ModPower.mk p n y = 0) : Prec n x := by
  intro nz
  by_contra! h
  let b := (p:ℚ_[p])^n * x⁻¹
  have pn : (p:ℚ_[p])^n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have vb : 1 ≤ b.valuation := by
    rw [Padic.valuation_mul pn (inv_ne_zero nz),Padic.valuation_pow,Padic.valuation_p, Padic.valuation_inv]
    omega
  let z : ℤ_[p] := ⟨b,(Padic.norm_le_one_iff_val_nonneg _).mpr (by omega)⟩
  obtain ⟨t,ht⟩ := (Prec.coe_dvd z 1).mp (fun _ => vb)
  rw [pow_one] at ht
  obtain ⟨w,hw⟩ := (ModPower.mk_eq_zero ..).mp dvd
  have eq : zWitt p k z * y = (p:WittVector p k)^n := by
    apply IsFractionRing.injective _ (FractionRing (WittVector p k))
    rw [map_mul, ← hf, ← hy, ← map_mul,show (z:ℚ_[p]) * x = p^n from inv_mul_cancel_right₀ nz _]
    simp
  rw [hw,mul_left_comm] at eq
  have eq' : zWitt p k z * w = 1 :=
    mul_left_cancel₀ (pow_ne_zero n (WittVector.p_nonzero p k)) (by rw [eq,mul_one])
  rw [ht,map_mul,map_natCast] at eq'
  have e := congrArg WittVector.constantCoeff eq'
  rw [map_mul,map_mul,map_natCast,CharP.cast_eq_zero k p,zero_mul,zero_mul,map_one] at e
  exact zero_ne_one e

variable {I : Type}

def weakCoeffs (V : Matrix I I (GW p)) : Coefs p I := fun i j => (V i j).coeff

def Rate (V : Matrix I I (GW p)) (c : ℕ) : Prop := ∀ i j, (V i j).Support c

lemma Rate.dagger {V : Matrix I I (GW p)} {c : ℕ} (r : Rate V c) :
    Dagger (weakCoeffs V) c := fun i j _ _ h => (r i j).dvd h

variable [Fintype I] [DecidableEq I]

def teichTrace (V : Matrix I I (GW p)) (d : ℕ)
    (k : Type) [Field k] [CharP k p] [Finite k] [Fintype kˣ] : WittVector p k :=
  ∑ a : kˣ, (((List.range d).map (fun i => V.map (GW.evalTeich p (a^(p^i))))).prod).trace

private lemma map_trace {S R J : Type} [CommRing S] [CommRing R] [Fintype J] [DecidableEq J]
    (g : S →+* R) (A : Matrix J J S) : g A.trace = (g.mapMatrix A).trace := by
  simp [Matrix.trace]

variable {V : Matrix I I (GW p)} {d n M c : ℕ}

private lemma teich_mod [Fintype kˣ] (hk : Nat.card k = p^d) (pos : 0 < d)
    (r : Rate V c) (le : c*n < M) :
    ModPower.mk p n (teichTrace V d k) =
    ModPower.mk p n
      (zWitt p k ((((p^d : ℕ):ℤ_[p])-1) * (winMat (weakCoeffs V) M ^ d).trace)) := by
  let g : WittVector p k →+* _ := ModPower.mk p n
  let h := g.comp (zWitt p k)
  let f := ModPower.map p n (zWitt p k)
  let B := V.map (rGWn p n)
  let A := h.mapMatrix (winMat (weakCoeffs V) M)
  let t (a : kˣ) := Units.map g.toMonoidHom (teichU p a)
  change g _ = h (_ * _)
  rw [map_mul,map_sub,map_natCast,map_one,map_trace,map_pow,
      ← Affine.trace_formula le (Fact.out : p.Prime).one_lt B
        (fun i j l high => r i j _ _ high) f A _ d pos t]
  · rw [teichTrace,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_trace,map_list_prod,List.map_map]
    congr 2
    congr 1
    ext i x y
    change g (GW.evalTeich p _ (V x y)) =
      LaurentPolynomial.eval₂ f _ (rGWn p n (V x y))
    rw [GW.mk_evalTeich p n _ f,teichU,map_pow,map_pow]
    rfl
  · intro j
    simp only [t, ← map_zpow]
    change ∑ a : kˣ, g ((teichU p a ^ j : (WittVector p k)ˣ):WittVector p k) = _
    rw [← map_sum,orth,hk]
    split <;> simp
  · intro x y
    change h _ = f ((rGWn p n (V _ _)).coeff _)
    rw [coeff_rGWn,ModPower.map_mk]; rfl

def TeichMoment (L : PolyFrac ℚ) (V : Matrix I I (GW p)) : Prop :=
  ∀ d, 0 < d → ∀ [Fintype (GaloisField p d)ˣ],
    (p:FractionRing (WittVector p (GaloisField p d))) ^ d * (L.ghost d : ℚ) =
      algebraMap _ _ (teichTrace V d (GaloisField p d))

theorem match_teich {L : PolyFrac ℚ} (moment : TeichMoment L V)
    (r : Rate V c) (le : c*n < M) :
    Match (L.map (Rat.castHom _)) (weakCoeffs V) M n := by
  intro d pos
  rw [PolyFrac.ghost_map,Rat.coe_castHom]
  let K := GaloisField p d
  let B := (((p^d : ℕ):ℤ_[p])-1) * (winMat (weakCoeffs V) M ^ d).trace
  obtain ⟨f,hf⟩ := lift (p:=p) (k:=K)
  let : Fintype Kˣ := Fintype.ofFinite _
  refine contract f hf n (zWitt p K B - teichTrace V d K) ?_ ?_
  · have b : (B:ℚ_[p]) = ((p:ℚ_[p])^d - 1) * ((winMat (weakCoeffs V) M ^ d).trace : ℚ_[p]) := by
      simp [B]
    rw [map_sub, ← b,hf,map_mul f,map_pow,map_natCast,map_ratCast,moment d pos,map_sub]
  · rw [map_sub,teich_mod (GaloisField.card p d pos.ne') pos r le,sub_self]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
