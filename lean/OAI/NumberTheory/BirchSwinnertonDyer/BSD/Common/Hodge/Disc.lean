module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.OuterSpike

/-!
# The radius-one ring

The Banach ring `Disc p` is built using the outer envelope
(the envelope with ξ/p), inside B_dR.
We set up the rings, inclusions and norms.
We call elements from A_inf[1/p] rational. These are dense;
a rational element in the unit ball is already in A_inf[[p]/p],
i.e. a polynomial in [p]/p.

In other files we put a Gauss valuation on `Disc p`, to be used for

* algebraic constants of Frac(B_cris),
* injectivity of Frobenius,
* fundamental exact sequence kernel calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open BDR

variable (p : Nat.Primes)

@[no_expose] def discIntRing : InRing (BDR p) :=
  (InRing.exists_range (outer.env p).toSubring).choose

/-- Outer envelope. -/
abbrev DiscInt := (discIntRing p).R

namespace DiscInt

lemma range : (discIntRing p).range = (outer.env p).toSubring :=
  (InRing.exists_range _).choose_spec

lemma isEnv : IsEnv p outer (DiscInt p) where
  inj := (discIntRing p).inj
  env x := by
    change x ∈ (outer.env p).toSubring ↔ _
    rw [← range]; rfl

instance : IsAdicComplete (Ideal.span {(p : DiscInt p)}) (DiscInt p) :=
  (isEnv p).complete

lemma regular : IsRegular (p : DiscInt p) :=
  .of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma has_acris (x : ACris p) :
    algebraMap _ _ x ∈ (discIntRing p).range := by
  rw [range]
  exact Outer.acris_le_env (ACris.mem p x)

instance : Algebra (ACris p) (DiscInt p) :=
  (discIntRing p).algebra (has_acris p)

instance : IsScalarTower (ACris p) (DiscInt p) (BDR p) :=
  (discIntRing p).isTower (has_acris p)

instance : Algebra ℤ_[p] (DiscInt p) :=
  Algebra.compHom _ (algebraMap _ (ACris p))

instance : IsScalarTower ℤ_[p] (DiscInt p) (BDR p) := by
  refine .of_algebraMap_eq fun x => ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (ACris p) (BDR p),
      IsScalarTower.algebraMap_apply (ACris p) (DiscInt p)]
  rfl

instance : Algebra (AInf p) (DiscInt p) :=
  Algebra.compHom _ (algebraMap _ (ACris p))

instance : IsScalarTower (AInf p) (DiscInt p) (BDR p) := by
  refine .of_algebraMap_eq fun x => ?_
  rw [IsScalarTower.algebraMap_apply (AInf p) (ACris p) (BDR p),
      IsScalarTower.algebraMap_apply (ACris p) (DiscInt p)]
  rfl

end DiscInt

/-- The Banach ring via gauge of the outer envelope. -/
abbrev Disc := InvertP p (DiscInt p)

namespace Disc

open InvertP

instance : T2Space (Disc p) := t2Space p (DiscInt.regular p)

instance : NormedCommRing (Disc p) := normedCommRing p

instance : Algebra (Disc p) (BDR p) :=
  (liftAlg p (IsScalarTower.toAlgHom ℤ_[p] (DiscInt p) (BDR p))).toRingHom.toAlgebra

instance : IsScalarTower (DiscInt p) (Disc p) (BDR p) :=
  .of_algebraMap_eq (fun x => (liftAlg_algebraMap p
    (IsScalarTower.toAlgHom ℤ_[p] (DiscInt p) (BDR p)) x).symm)

lemma inj : Function.Injective (algebraMap (Disc p) (BDR p)) :=
  lift_injective p _ _ (DiscInt.isEnv p).inj

instance : CharZero (Disc p) := .of_module (BDR p)

instance : FaithfulSMul (Disc p) (BDR p) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj p)

instance : IsScalarTower ℤ_[p] (Disc p) (BDR p) :=
  .to₁₃₄ _ (DiscInt p) _ _

instance : IsScalarTower ℚ_[p] (Disc p) (BDR p) :=
  .of_algebraMap_eq fun x =>
    ((liftAlg p (IsScalarTower.toAlgHom ℤ_[p] (DiscInt p) (BDR p))).commutes x).symm

instance : Algebra (ACris p) (Disc p) :=
  Algebra.compHom _ (algebraMap _ (DiscInt p))

instance : IsScalarTower (ACris p) (DiscInt p) (Disc p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower (ACris p) (Disc p) (BDR p) :=
  .to₁₃₄ _ (DiscInt p) _ _

instance : Algebra (AInf p) (Disc p) :=
  Algebra.compHom _ (algebraMap _ (DiscInt p))

instance : IsScalarTower (AInf p) (DiscInt p) (Disc p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower (AInf p) (Disc p) (BDR p) :=
  .to₁₃₄ _ (DiscInt p) _ _

abbrev asIn : InRing (BDR p) where
  R := Disc p
  inj := inj p

instance (priority := 100) tower (A R : Type*) [CommRing A] [CommRing R]
    [Algebra A (Disc p)] [Algebra A (BDR p)] [IsScalarTower A (Disc p) (BDR p)]
    [Algebra R (Disc p)] [Algebra R (BDR p)] [IsScalarTower R (Disc p) (BDR p)]
    [Algebra A R] [IsScalarTower A R (BDR p)] :
    IsScalarTower A R (Disc p) :=
  (asIn p).tower A R

instance (priority := 100) faithful (A : Type*) [CommRing A]
    [Algebra A (Disc p)] [Algebra A (BDR p)] [IsScalarTower A (Disc p) (BDR p)]
    [FaithfulSMul A (BDR p)] :
    FaithfulSMul A (Disc p) :=
  (asIn p).faithful A

lemma pp_bdr (n : ℤ) : algebraMap (Disc p) (BDR p) (pp p n) = p ^ n := by
  rw [← algebraMap_zpow, ← IsScalarTower.algebraMap_apply, map_zpow₀, map_natCast]

lemma mem_plus (x : Disc p) : algebraMap _ _ x ∈ plus p := by
  obtain ⟨n,a,h⟩ := clear p x
  have ha := outer.env_plus ((DiscInt.isEnv p).mem a)
  have hm := (plus p).mul_mem (inv_p_pow_mem_plus p n) ha
  rwa [IsScalarTower.algebraMap_apply _ (Disc p), ← h, map_mul, map_pow, map_natCast,
    inv_mul_cancel_left₀ (p_pow_ne_zero p n)] at hm

lemma ainf_inj : Function.Injective (algebraMap (AInf p) (Disc p)) :=
  FaithfulSMul.algebraMap_injective ..

lemma norm_ainf (x : AInf p) : ‖algebraMap _ (Disc p) x‖ ≤ 1 :=
  norm_algebraMap_le p (algebraMap _ (DiscInt p) x)

variable {p}

/-- Rational here means from A_inf[1/p]. -/
def Rational (x : Disc p) : Prop := IsRat (algebraMap _ (BDR p) x)

namespace Rational

variable {x y : Disc p}

lemma ainf (a : AInf p) : Rational (algebraMap _ (Disc p) a) := by
  rw [Rational, ← IsScalarTower.algebraMap_apply]
  exact IsRat.of_ainf a

lemma add (hx : Rational x) (hy : Rational y) : Rational (x+y) := by
  rw [Rational, map_add]
  exact IsRat.add hx hy

lemma mul (hx : Rational x) (hy : Rational y) : Rational (x*y) := by
  rw [Rational, map_mul]
  exact IsRat.mul hx hy

lemma neg (hx : Rational x) : Rational (-x) := by
  simpa using (ainf (-1 : AInf p)).mul hx

lemma sub (hx : Rational x) (hy : Rational y) : Rational (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma pp (p : Nat.Primes) (j : ℤ) : Rational (pp p j : Disc p) := by
  rw [Rational, pp_bdr]
  cases j with
  | ofNat n =>
    simpa using IsRat.of_ainf ((p : AInf p)^n)
  | negSucc n =>
    rw [zpow_negSucc, ← one_div]
    exact IsRat.divide (by simpa using IsRat.of_ainf (1 : AInf p)) _

lemma clear (hx : Rational x) :
    ∃ (n : ℕ) (a : AInf p), (p : Disc p)^n * x = algebraMap _ _ a := by
  obtain ⟨n,a,h⟩ := hx
  exact ⟨n,a,inj p (by rw [map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply, h])⟩

end Rational

lemma approx (x : Disc p) (m : ℕ) : ∃ y, Rational y ∧ ‖x-y‖ ≤ rad p m := by
  obtain ⟨n,a,h⟩ := clear p x
  obtain ⟨b,hd,hb⟩ := (DiscInt.isEnv p).approx_raw a (n+m)
  refine ⟨pp p (-n) * algebraMap _ _ b, (Rational.pp p _).mul ?_, ?_⟩
  · rw [Rational, ← IsScalarTower.algebraMap_apply]
    exact outer.rat_raw hb
  rw [← mul_le_mul_iff_right₀ (rad_pos p n), ← rad_add, ← norm_pp_mul, mul_sub,
      pp_mul_cancel, pp_natCast, h, ← map_sub, ← Nat.cast_add]
  exact norm_algebraMap_le_rad p hd

/-- The coordinate [p]/p. -/
def Z (p : Nat.Primes) : Disc p := pp p (-1) * algebraMap _ _ (AInf.z p)

lemma Z_bdr (p : Nat.Primes) :
    algebraMap _ _ (Z p) = 1 - Outer.Y p := by
  rw [Z, map_mul, pp_bdr, zpow_neg, zpow_one, ← IsScalarTower.algebraMap_apply,
      inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr p.2.ne_zero), mul_sub, Outer.mul_Y,
      map_sub, map_natCast, mul_one, sub_sub_cancel]

lemma norm_Z (p : Nat.Primes) : ‖Z p‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := ((DiscInt.isEnv p).env _).mp (outer.raw_le_env
    ((outer.raw p).sub_mem (outer.raw p).one_mem (Outer.Y_raw p)))
  exact (norm_le_one _).mpr ⟨x, inj p (by rw [← IsScalarTower.algebraMap_apply, hx, Z_bdr])⟩

/-- A rational element of the unit ball is a polynomial
in [p]/p over A_inf (by the saturation property of raw envelopes). -/
lemma raw_induction {P : Disc p → Prop}
    (ainf : ∀ a : AInf p, P (algebraMap _ _ a))
    (z : P (Z p))
    (sub : ∀ {x y}, P x → P y → P (x-y))
    (mul : ∀ {x y}, P x → P y → P (x*y))
    {x : Disc p} (hx : Rational x) (hn : ‖x‖ ≤ 1) : P x := by
  have P0 : P 0 := by simpa using ainf 0
  have P1 : P 1 := by simpa using ainf 1
  let E := DiscInt.isEnv p
  let f := algebraMap (DiscInt p) (Disc p)
  have atom (n : ℕ) : P (f (E.atom n)) := by
    induction n with
    | zero =>
      rw [show f (E.atom 0) = 1 by
        apply inj p
        rw [← IsScalarTower.algebraMap_apply, E.map_atom, outer.atom_zero, map_one]]
      exact P1
    | succ n ih =>
      obtain ⟨a,ha⟩ := Outer.Y_div_atom p n
      have he : f (E.atom (n+1)) = (1 - Z p) * (f (E.atom n) * algebraMap _ _ a) :=
        inj p (by rw [← IsScalarTower.algebraMap_apply, E.map_atom, ha, map_mul, map_sub,
          map_one, Z_bdr, sub_sub_cancel, map_mul, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply, E.map_atom])
      rw [he]
      exact mul (sub P1 z) (mul ih (ainf a))
  obtain ⟨x,rfl⟩ := (norm_le_one _).mp hn
  rw [Rational, ← IsScalarTower.algebraMap_apply] at hx
  refine E.raw_induction (P := fun a => P (f a)) ?_ ?_
    (outer.raw_of_wide (E.wide x) hx)
  · intro n a
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul (atom n) (ainf a)
  · intro x y hx hy
    rw [map_add]
    simpa using sub hx (sub P0 hy)

lemma Rational.saturated {x : Disc p} (hx : Rational x) {a : TiltInt p} {b : AInf p}
    (h : algebraMap _ _ b = algebraMap _ _ (AInf.teich a) * x) :
    AInf.teich a ∣ b := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero, zero_mul, map_eq_zero_iff _ (ainf_inj p)] at h
    exact h ▸ dvd_zero _
  obtain ⟨n,c,hc⟩ := hx.clear
  have hp := AInf.pair (show AInf.red (AInf.teich a) ≠ 0 by simpa using ha)
  rw [← (hp.pow_left n).cancel']
  exact ⟨c, ainf_inj p (by
    rw [map_mul, map_pow, map_natCast, h, mul_left_comm, hc, map_mul])⟩

end Disc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
