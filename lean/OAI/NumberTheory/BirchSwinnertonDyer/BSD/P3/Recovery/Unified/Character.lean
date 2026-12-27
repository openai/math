module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density.Density
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified

open P2 Common NumberField
abbrev three : Nat.Primes := ⟨3, by decide⟩

variable {S : Finset Nat.Primes}

structure Suitable (S : Finset Nat.Primes) (F : Level) : Prop where
  degree : Module.finrank ℚ F = 2
  discr : |NumberField.discr F| = 3
  visible : GalRam.subgroup ℚ S ≤ F.res.ker
  norm_lb (w : FPlace F) : 3 ≤ w.q

def Extension (F E : Level) : Place ℚ → Prop
  | .finite v => ∀ w : FPlace E, w.p = v.p → w.inertiaOver ℚ = ⊥
  | .infinite _ => E = F

def Allow {M : Type} (F : Level) (v : Place ℚ) (c : GQ → M) : Prop :=
  ∃ E : Level, Extension F E v ∧ Function.FactorsThrough c E.res

variable {M : CRep ℤ (GalS ℚ S)}

def probe : (v : Place ℚ) → GalAbs v.Completion
  | .finite v => localFrob v.Completion
  | .infinite v => v.localConj

def Unram {M : Type} [Zero M] : Place ℚ → (GQ → M) → Prop
  | .finite v, c => ∀ x ∈ v.inertia, c x = 0
  | .infinite _, _ => True

def Active (ℓ : Nat.Primes) : Place ℚ → Prop
  | .finite _ => True
  | .infinite _ => ℓ.val = 2

def Represents (M : CRep ℤ (GalS ℚ S)) (F : Level) (ℓ : Nat.Primes) : Prop :=
  ∀ (v : Place ℚ) (x : M), ∃ c : M.absGal.Z1, Allow F v c ∧ Unram v c ∧
    (Active ℓ v → c (v.loc (probe v)) = x)

open IntermediateField Filter
open scoped Topology LocalNorm

variable {ℓ p q : Nat.Primes}

/-! ## The Chebotarev prime -/

-- Parallel to the norm descent in `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Power`.
private lemma shift {x : Qbar} (hx : x ^ ℓ.val = p.val) :
    ∃ g : GQ, cycMod ℚ ℓ.val g = 1 ∧ g x ≠ x := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar ℓ.val
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {ℓ.val} ℚ E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  by_contra! h
  have e : x ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro g hg
    have he := (E.mem_fixingSubgroup_iff g).mp hg ζ (mem_adjoin_simple_self ℚ ζ)
    apply h
    exact Units.ext (by simpa using (cycMod_unique_nat g hζ 1).mpr (by simpa using he))
  let y : E := ⟨x,e⟩
  have hy : y ^ ℓ.val = algebraMap ℚ E p.val := by
    apply E.val.injective
    rw [map_pow, map_natCast, map_natCast]
    exact hx
  have k := congrArg (Algebra.norm ℚ) hy
  rw [map_pow, Algebra.norm_algebraMap, IsCyclotomicExtension.Rat.finrank ℓ.val E,
    Nat.totient_prime ℓ.prop] at k
  have k' := congrArg (padicValRat p.val) k
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self p.prop.one_lt] at k'
  simpa [Nat.cast_sub ℓ.prop.one_lt.le] using congrArg (fun i : ℤ => (i : ZMod ℓ.val)) k'.symm

-- If p^k were 1 in the residue field (k = (q-1)/ℓ), every root would
-- be fixed by Frobenius modulo the prime. Since q ≠ p,ℓ, Frobenius
-- must then fix the roots exactly. (Compare also P8.Basis.Power.power_frob.)
private lemma all_fixed (hp : q ≠ p) (hl : q ≠ ℓ) {k : ℕ} (eq : q.val = ℓ.val * k + 1)
    (he : (p.val : ZMod q.val)^k = 1) {x : Qbar} (hx : x ^ ℓ.val = p.val) :
    (ratPlace q).arithFrob x = x := by
  let v := ratPlace q
  let y := v.prolong x
  let σ := localFrob v.Completion
  have hy : y ^ ℓ.val = p.val := by rw [← map_natCast v.prolong, ← hx, map_pow]
  have unit {r : Nat.Primes} (h : q ≠ r) :
      ‖(r.val : AlgebraicClosure v.Completion)‖ = 1 := by
    simpa [norm_prime_one v h] using norm_algebraMap (AlgebraicClosure v.Completion)
      (r.val : v.Completion)
  have ny : ‖y‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg y) ℓ.prop.ne_zero).mp (by rw [← norm_pow, hy, unit hp])
  have y0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [ny]; exact one_ne_zero)
  apply v.prolong.injective
  refine (Place.loc_apply (.finite v) σ x).trans ?_
  change σ y = y
  rw [← div_eq_one_iff_eq y0]
  apply root_eq_one (unit hl)
  · rw [div_pow, ← map_pow, hy, map_natCast,
      div_self (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
  rw [div_sub_one y0, norm_div, ny, div_one, ← sub_add_sub_cancel _ (y^q.val)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · have c : Nat.card (LocalRes v.Completion) = q.val := v.card_localRes
    exact c ▸ localFrob_spec v.Completion y ny.le
  · have e : y^q.val = (p.val : AlgebraicClosure v.Completion)^k * y := by
      rw [eq, pow_succ, pow_mul, hy]
    rw [e, ← sub_one_mul, norm_mul, ny, mul_one]
    have ep : ‖(p.val : v.Completion)^k - 1‖ < 1 := by
      have h : (q.val : ℤ) ∣ (p.val : ℤ)^k - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [he])
      simpa using (Padic.norm_intCast_lt_one_iff (p := q.val)).mpr h
    rw [← map_natCast (algebraMap v.Completion (AlgebraicClosure v.Completion)),
      ← map_pow, ← map_one (algebraMap v.Completion (AlgebraicClosure v.Completion)),
      ← map_sub, norm_algebraMap, norm_one, mul_one]
    exact ep

private lemma prime_choice (ℓ p : Nat.Primes) :
    ∃ (q : Nat.Primes) (k : ℕ), q ≠ p ∧ 2 < q.val ∧ q.val - 1 = ℓ.val * k ∧
      (p.val : ZMod q.val)^k ≠ 1 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : Qbar) ℓ.prop.pos
  obtain ⟨g,hg,move⟩ := shift hx
  have ev : ∀ᶠ u in 𝓝 g, u x ≠ x :=
    have c := OpenSubgroup.isClosed ⟨_, stabilizer_isOpen_of_isIntegral (K := ℚ) x⟩
    c.isOpen_compl.mem_nhds move
  have ev' := (eventually_cofinite_ne p).and ((eventually_cofinite_ne ℓ).and
    (eventually_cofinite_ne (⟨2, by decide⟩ : Nat.Primes)))
  obtain ⟨q,⟨hq,u,hu⟩,hp,hl,h2⟩ :=
    ((P1.Density.frequent_mod ℓ.val ev).and_eventually ev').exists
  have hd : ℓ.val ∣ q.val - 1 := (ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_sub q.prop.one_lt.le, hq, hg]; simp)
  obtain ⟨k,hk⟩ := hd
  refine ⟨q,k,hp,lt_of_le_of_ne q.prop.two_le (fun e => h2 (Subtype.ext e.symm)),hk,?_⟩
  intro he
  have hr : (u⁻¹ x)^ℓ.val = p.val := by rw [← map_pow, hx, map_natCast]
  apply hu
  change u ((ratPlace q).arithFrob (u⁻¹ x)) = x
  rw [all_fixed hp hl (by have := q.prop.one_lt; omega) he hr]
  exact u.apply_symm_apply _

/-! ## Character of the cyclotomic layer -/

private lemma residue_char {X : Type} [AddCommGroup X] (hc : Nat.card X = ℓ.val)
    (a : (ZMod q.val)ˣ) {k : ℕ} (hk : q.val - 1 = ℓ.val * k) (ha : a^k ≠ 1) (x : X) :
    ∃ f : Additive (ZMod q.val)ˣ →+ X, f (Additive.ofMul a) = x := by
  let A := Additive (ZMod q.val)ˣ
  let e : A ≃+ ZMod (Nat.card A) := (zmodAddCyclicAddEquiv inferInstance).symm
  have c : Nat.card A = ℓ.val * k := by
    change Nat.card (ZMod q.val)ˣ = _
    rw [Nat.card_units, Nat.card_zmod, hk]
  have := isAddCyclic_of_prime_card hc
  let r := (ZMod.castHom (show ℓ.val ∣ Nat.card A from ⟨k,c⟩) (ZMod ℓ.val))
  let b := Additive.ofMul a
  have nz : r (e b) ≠ 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    intro h
    apply ha
    suffices k • b = 0 from congrArg Additive.toMul this
    apply e.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul, ← ZMod.natCast_zmod_val (e b),
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    apply dvd_trans (dvd_of_eq (c.trans (mul_comm ..)))
    exact mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff ..).mp h)
  let t := (zmodAddCyclicAddEquiv this).symm.trans (ZMod.ringEquivCongr hc).toAddEquiv
  refine ⟨t.symm.toAddMonoidHom.comp
    ((AddMonoidHom.mulLeft (t x / r (e b))).comp (r.toAddMonoidHom.comp e.toAddMonoidHom)), ?_⟩
  change t.symm (t x / r (e b) * r (e b)) = x
  rw [div_mul_cancel₀ _ nz, t.symm_apply_apply]

-- Construction as in the former Dyadic argument (there at q = 3).
private lemma layer (q : Nat.Primes) (h : 2 < q.val) :
    ∃ E : Level, IsCyclotomicExtension {q.val} ℚ E := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar q.val
  let K := ℚ⟮ζ⟯
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  have cyc : IsCyclotomicExtension {q.val} ℚ K :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have gal := IsCyclotomicExtension.isGalois {q.val} ℚ K
  exact ⟨⟨@FiniteGaloisIntermediateField.mk _ _ _ _ _ K _ gal,
    IsCyclotomicExtension.Rat.isTotallyComplex K h⟩, cyc⟩

private lemma layer_ker (E : Level) (q : Nat.Primes) [IsCyclotomicExtension {q.val} ℚ E] :
    E.res.ker = (cycMod ℚ q.val).ker := by
  let ζ := IsCyclotomicExtension.zeta q.val ℚ E
  have hζ : IsPrimitiveRoot ζ q.val := IsCyclotomicExtension.zeta_spec ..
  ext g
  have e := cycMod_unique_nat g
    (hζ.map_of_injective E.toIntermediateField.val.injective) 1
  rw [Nat.cast_one, pow_one] at e
  change _ ↔ g (ζ : Qbar) = ζ at e
  rw [← Level.coe_res, Subtype.val_inj] at e
  change E.res g = 1 ↔ _ = 1
  rw [Units.ext_iff, Units.val_one, e]
  refine ⟨fun h => by rw [h]; rfl, fun h => AlgEquiv.coe_toAlgHom_injective ?_⟩
  refine AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ) ?_
  rintro _ rfl
  exact h

private lemma nd (e : p ≠ q) : ¬ p.val ∣ q.val :=
  fun h => e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp h))

private lemma visible (E : Level) {s : Set Nat.Primes} (hq : q ∈ s)
    [IsCyclotomicExtension {q.val} ℚ E] : GalRam.subgroup ℚ s ≤ E.res.ker := by
  rw [layer_ker E q]
  refine GalRam.subgroup_le (OpenSubgroup.isClosed ⟨_,cycMod_open_ker ℚ q.val⟩)
    fun v hv _ hg => cycMod_inertia v (nd ?_) hg
  rintro e; exact hv (e.symm ▸ hq)

private lemma unram (E : Level) (q : Nat.Primes) [IsCyclotomicExtension {q.val} ℚ E]
    (w : FPlace E) (hw : w.p ≠ q) : w.inertiaOver ℚ = ⊥ := by
  have h : FieldUnram ℚ E {q} := by
    refine (fieldUnram_iff_subgroup _ (L := E) E.toIntermediateField.val).mpr ?_
    intro g hg x
    have e : E.res g = 1 := visible E (Set.mem_singleton q) hg
    exact (Level.coe_res ..).symm.trans (by rw [e]; rfl)
  rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver ℚ w]
  exact h w hw

private lemma suitable (F : Level) [IsCyclotomicExtension {three.val} ℚ F]
    (h : three ∈ S) : Suitable S F where
  degree := (IsCyclotomicExtension.Rat.finrank three.val F).trans (by decide)
  discr := (congrArg abs (IsCyclotomicExtension.Rat.discr_prime three.val F)).trans
    (by norm_num [three])
  visible := visible F (q := three) h
  norm_lb w := by
    suffices w.q ≠ 2 by have := w.one_lt_q; omega
    intro e
    have hw : w.p ≠ three := by
      have hp : w.p.val ≤ w.q := by
        have h := FPlace.q_below_le ℚ w
        rw [FPlace.below_rat] at h
        exact h
      rintro h; rw [h, e] at hp; exact (by decide : ¬ three.val ≤ 2) hp
    have hζ := IsCyclotomicExtension.zeta_spec three.val ℚ F
    have hmap := hζ.map_of_injective (algebraMap F (AlgebraicClosure F)).injective
    have hz := (cycMod_unique_nat w.arithFrob hmap 1).mpr (by rw [AlgEquiv.commutes, pow_one])
    rw [cycMod_arithFrob w (nd hw), e] at hz
    exact (by decide : ((2 : ℕ) : ZMod three.val) ≠ (1 : ℕ)) hz

private lemma lift_cyclo (E : Level) [IsCyclotomicExtension {q.val} ℚ E]
    (triv : ∀ g x, M.ρ g x = x) (f : Additive (ZMod q.val)ˣ →+ M) :
    ∃ c : M.absGal.Z1, (∀ g, c g = f (Additive.ofMul (cycMod ℚ q.val g))) ∧
      Function.FactorsThrough c E.res := by
  let χ := cycMod ℚ q.val
  let h (g) := f (Additive.ofMul (χ g))
  have fac : Function.FactorsThrough h E.res := by
    intro a b e
    suffices χ a = χ b by simp only [h, this]
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    change _ ∈ (cycMod ℚ q.val).ker
    rw [← layer_ker E q, MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
  refine ⟨CRep.Z1.mk h ?_ ?_, fun _ => rfl, fac⟩
  · change Continuous h
    rw [← fac.extend_comp (fun _ => 0)]
    exact continuous_of_discreteTopology.comp E.continuous_res
  · intro a b
    change h (a*b) = h a + M.ρ _ (h b)
    simp [triv, h]

lemma representatives (triv : ∀ g x, M.ρ g x = x)
    (hc : Nat.card M = ℓ.val) (h : three ∈ S) :
    ∃ F : Level, Suitable S F ∧ Represents M F ℓ := by
  obtain ⟨F,_⟩ := layer three (by decide)
  refine ⟨F, suitable F h, ?_⟩
  rintro (v | v) x
  · obtain ⟨q,k,hp,h2,hk,ha⟩ := prime_choice ℓ v.p
    let a := cycMod ℚ q.val v.arithFrob
    have u : (a : ZMod q.val) = v.p.val := cycMod_arithFrob v (nd hp.symm)
    have n : a ^ k ≠ 1 := by
      intro e; apply ha
      rw [← u, ← Units.val_pow_eq_pow_val, e, Units.val_one]
    obtain ⟨E,_⟩ := layer q h2
    obtain ⟨f,hf⟩ := residue_char hc a hk n x
    obtain ⟨c,eq,fac⟩ := lift_cyclo E triv f
    refine ⟨c, ⟨E, ?_, fac⟩, ?_, fun _ => (eq v.arithFrob).trans hf⟩
    · intro w e; exact unram E q w (e ▸ hp.symm)
    · intro g hg; rw [eq, cycMod_inertia v (nd hp.symm) hg]; exact map_zero f
  · by_cases hl : ℓ.val = 2
    · let a := cycMod ℚ three.val (v.loc v.localConj)
      have n : a ^ 1 ≠ 1 := by
        have e : a = -1 := cycMod_loc_arch v three.val
          (mt v.localConj_eq_one_iff.mp (not_not.mpr v.isReal_rat))
        rw [e]; decide
      obtain ⟨f,hf⟩ := residue_char hc a (by rw [hl]; decide) n x
      obtain ⟨c,eq,fac⟩ := lift_cyclo F triv f
      exact ⟨c, ⟨F,rfl,fac⟩, True.intro, fun _ => (eq _).trans hf⟩
    · exact ⟨0, ⟨F,rfl,by intros _ _ _; rfl⟩, True.intro, fun z => (hl z).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified
