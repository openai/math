module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Levels and factorization through cyclotomic quotient

Every evaluation of finite image descends to a modulus with
squarefree auxiliaries. A high primitive evaluation cannot descend
at lower p-exponent. The target here can have zero divisors.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Common PowerSeries

variable (p : Nat.Primes)

lemma ρ_cyc (j : ℕ) (g) :
    ρ p j (cyc ℚ p g) = cycMod ℚ (p.val ^ j) g :=
  Units.ext (cyc_toZModPow g p j)

lemma cycMod_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (cycMod ℚ n) :=
  Plate.cycMod_rat_surjective n

lemma cycMod_one_of_dvd {n k : ℕ} [NeZero n] [NeZero k] (d : k ∣ n)
    {g} (h : cycMod ℚ n g = 1) :
    cycMod ℚ k g = 1 := by
  apply Units.ext
  rw [cycMod_cast g d,h,Units.val_one,map_one,Units.val_one]

@[expose] def level (m : Finset Nat.Primes) (i : ℕ) :=
  p.val ^ i * ∏ q ∈ m, q.val

instance (m i) : NeZero (level p m i) :=
  ⟨mul_ne_zero (pow_ne_zero _ p.prop.ne_zero) (Finset.prod_ne_zero_iff.mpr
    (fun q _ => q.prop.ne_zero))⟩

variable {p} (τ : Branch p) (m : Finset Nat.Primes)
variable {R : Type*} [CommRing R] (f : A p m →+* R)

lemma level_ker {j} (k : f (scalar p m (1+X)) ^ (p.val ^ j) = 1)
    {n : ℕ} [NeZero n] (d : level p m (rad p+j) ∣ n)
    {g} (hg : cycMod ℚ n g = 1) :
    f (galAux τ m g).val = 1 := by
  have tips_one : tips p m g = 1 := by
    funext q
    have e : q.val.val ∣ n :=
      dvd_trans (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun r : Nat.Primes => r.val) q.property) _) d
    rw [tips_apply,tip_apply,cycMod_one_of_dvd e hg,map_one]; rfl
  rw [val_galAux,tips_one,map_one,Units.val_one,mul_one,gal_apply]
  have d' : p.val ^ (rad p+j) ∣ n := dvd_trans (dvd_mul_right _ _) d
  exact (char_mod τ (f.comp (scalar p m)) k (y:=1)
    (by rw [ρ_cyc,cycMod_one_of_dvd d' hg,map_one])).trans (by simp)

lemma at_level {j} (k : f (scalar p m (1+X)) ^ (p.val ^ j) = 1)
    {n : ℕ} [NeZero n] (d : level p m (rad p+j) ∣ n) :
    ∃ ν : (ZMod n)ˣ →* R, ∀ g,
      f (galAux τ m g).val = ν (cycMod ℚ n g) := by
  let F := (Units.map f.toMonoidHom).comp (galAux τ m)
  have h : (cycMod ℚ n).ker ≤ F.ker := fun _ hg =>
    Units.ext (level_ker τ m f k d hg)
  let v := (cycMod ℚ n).liftOfSurjective (cycMod_surjective n) ⟨F,h⟩
  refine ⟨(Units.coeHom _).comp v, fun g => ?_⟩
  have e : v (cycMod ℚ n g) = F g := by
    unfold v MonoidHom.liftOfSurjective
    rw [MonoidHom.liftOfRightInverse_comp_apply]
  exact congrArg Units.val e.symm

lemma order_cuts {g : Λ p →+* R} {n : ℕ}
    (k : g (1+X)^n = 1) (hn : n ≠ 0) :
    ∃ j : ℕ, g (1+X) ^ (p.val ^ j) = 1 := by
  have ne : (n : ℤ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let u := PadicInt.unitCoeff ne
  let j := (n : ℤ_[p.val]).valuation
  have d := map_dvd g (groupLike_dvd p n u⁻¹.val)
  have e : u⁻¹.val * n = ((p.val ^ j : ℕ) : ℤ_[p.val]) := by
    rw [Units.inv_mul_eq_iff_eq_mul,Nat.cast_pow]
    exact PadicInt.unitCoeff_spec ne

  rw [e,groupLike_nat,groupLike_nat,map_sub,map_pow,k,map_one,sub_self,zero_dvd_iff,
    map_sub,map_pow,map_one,sub_eq_zero] at d
  exact ⟨j,d⟩

lemma finite_order (h : (Set.range fun g => f (galAux τ m g).val).Finite) :
    ∃ j : ℕ, f (scalar p m (1+X)) ^ (p.val ^ j) = 1 := by
  let F := (Units.map f.toMonoidHom).comp (galAux τ m)
  have fin : (Set.range F).Finite :=
    (h.preimage (Set.injOn_of_injective Units.val_injective)).subset (by
      rintro _ ⟨g,rfl⟩; exact ⟨g,rfl⟩)
  have : Finite F.range := fin
  obtain ⟨g,hg,e⟩ := cyc_full p (γ p)
  have k : f (scalar p m (1+X)) ^ Nat.card F.range = 1 := by
    have := congrArg (fun x : F.range => x.val.val)
      (pow_card_eq_one' (x:=F.rangeRestrict g))
    change (F g ^ _).val = 1 at this
    rw [Units.val_pow_eq_pow_val] at this
    change f (galAux τ m g).val ^ _ = 1 at this
    rwa [galAux_p τ m hg,gal_apply,e,char_γ] at this
  exact order_cuts (g:=f.comp (scalar p m)) k Nat.card_pos.ne'

lemma descends (h : (Set.range fun g => f (galAux τ m g).val).Finite) :
    ∃ (i : ℕ) (ν : (ZMod (level p m i))ˣ →* R), ∀ g,
      f (galAux τ m g).val = ν (cycMod ℚ (level p m i) g) := by
  obtain ⟨j,k⟩ := finite_order τ m f h
  exact ⟨_, at_level τ m f k dvd_rfl⟩

lemma cycMod_inertia_one {n : ℕ} [NeZero n] {g} (hg : g ∈ (ratPlace p).inertia)
    (h : ρ p (n.factorization p.val) (cyc ℚ p g) = 1) :
    cycMod ℚ n g = 1 := by
  let P := p.val ^ n.factorization p.val
  let K := n / P
  have kd : K ∣ n := Nat.ordCompl_dvd n _
  have pk : p.val.Coprime K := Nat.coprime_ordCompl p.prop (NeZero.ne n)
  have : NeZero K := ⟨(Nat.pos_of_dvd_of_pos kd (NeZero.pos n)).ne'⟩
  let x := (cycMod ℚ n g).val - 1
  have val : (x.val : ZMod n) = x := by simp
  have part (l : ℕ) [NeZero l] (d : l ∣ n) (e : cycMod ℚ l g = 1) : l ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom d (ZMod l)), val]
    unfold x
    rw [map_sub,← cycMod_cast,map_one,e,Units.val_one,sub_self]
  have pd := part P (Nat.ordProj_dvd ..) ((ρ_cyc ..).symm.trans h)
  have kd' := part K kd (cycMod_inertia _ (p.prop.coprime_iff_not_dvd.mp pk) hg)
  have : n ∣ x.val :=
    (show P*K = n from Nat.ordProj_mul_ordCompl_eq_self ..).symm.dvd |>.trans
      ((pk.pow_left _).mul_dvd_of_dvd_of_dvd pd kd')
  apply Units.ext
  exact sub_eq_zero.mp (val.symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr this))

lemma sharp {j} (pos : 0 < j)
    (k : IsPrimitiveRoot (f (scalar p m (1+X))) (p.val^j))
    (n : ℕ) [NeZero n]
    (h : ∀ g, cycMod ℚ n g = 1 → f (galAux τ m g).val = 1) :
    p.val ^ (rad p+j) ∣ n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  suffices le : rad p+i.succ ≤ n.factorization p.val from
    (pow_dvd_pow _ le).trans (Nat.ordProj_dvd ..)
  by_contra lt
  obtain ⟨g,hg,e⟩ := cyc_full p (γ p ^ (p.val ^ i))
  have hi : ρ p (rad p+i) (cyc ℚ p g) = 1 := by
    rw [e,map_pow,← order_γ p i]
    exact pow_orderOf_eq_one _
  have lo : ρ p (n.factorization p.val) (cyc ℚ p g) = 1 := by
    rw [← cast_ρ p (show n.factorization p.val ≤ rad p+i by omega),hi,map_one]
  have a := h g (cycMod_inertia_one hg lo)
  rw [galAux_p τ m hg,gal_apply,e,map_pow,Units.val_pow_eq_pow_val,char_γ,
    map_pow,map_pow] at a
  exact Nat.not_succ_le_self i
    ((Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp (k.dvd_of_pow_eq_one _ a))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
