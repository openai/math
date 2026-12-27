module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.CountImpl.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Reciprocity for two primes (finite coefficients)

Local calculation at a prime where all actions are trivial: if y
is unramified, then the cup vanishes iff pairing x-inertia against
y-Frobenius vanishes.

* If the cup vanishes, use its coboundary formula. Restricted in
  the second argument to inertia this formula is additive for the
  trivializing cochain c, so c vanishes on wild inertia. Now use the
  tame Frobenius relation to deduce vanishing of the pairing.
* Conversely, if this pairing vanishes, calculate the cup via
  the unramified group, on which H² vanishes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
namespace GW

open Nat (Primes)
open Common Function

open CRep
open CountImpl

section

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  {A B T : CRep ℤ (GalAbs F)}
  (P : Pair A B T) (a : A.Z1) (b : B.Z1)
  (ha : ∀ g, A.ρ g = 1) (hb : ∀ g, B.ρ g = 1) (ht : ∀ g, T.ρ g = 1)
  (hz : ∀ g ∈ localInertia F, b g = 0)
  [DiscreteTopology T]

omit [DiscreteTopology T] [LocalFld F] in
private lemma plusA (ha : ∀ g, A.ρ g = 1) (g h) : a (g*h) = a g + a h := by
  rw [a.mul, ha]
  rfl

include ha hb ht hz

private lemma cup_zero_of [Finite T]
    (h0 : ∀ g ∈ localInertia F, P.map (a g) (b (localFrob F)) = 0) :
    P.cup (H1.mk a) (H1.mk b) = 0 := by
  let s := ZHat.lift (localFrob F)
  let v := localDegreeMap F
  obtain ⟨c, hc, e⟩ := ((P.res s).cup_eq_zero_iff (A.restZ1 s a) (B.restZ1 s b)).mp
    ((T.res s).subsingleton_H_zhat 2 (by decide) |>.allEq _ _)
  change ∀ g h, T.ρ (s g) (c h) - c (g*h) + c g =
    P.map (a (s g)) (B.ρ (s g) (b (s h))) at e
  have inv : v.comp s = .id _ :=
    ZHat.hom_ext (by simp [s, v, localDegreeMap_frob])
  have near g : g⁻¹ * s (v g) ∈ localInertia F := by
    apply localDegreeMap_eq_one_iff.mp
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact (DFunLike.congr_fun inv _).symm
  have null i (hi : i ∈ localInertia F) h : P.map (a i) (b h) = 0 := by
    induction h using GalAbs.local_induction with
    | inertia h hh => rw [hz h hh, map_zero]
    | frob => exact h0 i hi
    | mul _ _ h k => rw [plusA b hb, map_add, h, k, add_zero]
    | closed => exact isClosed_eq (P.continuous_map continuous_const b.continuous) continuous_const
  rw [P.cup_eq_zero_iff]
  refine ⟨fun g => c (v g), hc.comp v.continuous, fun g h => ?_⟩
  specialize e (v g) (v h)
  rw [ht, hb] at e ⊢
  beta_reduce
  rw [map_mul]
  refine e.trans ?_
  change P.map (a (s (v g))) (b (s (v h))) = P.map (a g) (b h)
  rw [← mul_inv_cancel_left h (s (v h)), plusA b hb, hz _ (near h), add_zero,
      ← mul_inv_cancel_left g (s (v g)), plusA a ha, map_add, LinearMap.add_apply, null _ (near g), add_zero]

private lemma of_cup_zero
    (p : Primes) (hp : (p.val : LocalRes F) ≠ 0)
    {n : ℕ} (hk : KilledBy (p.val ^ n) T)
    (he : Nat.card (LocalRes F) ≡ 1 [MOD p.val ^ n])
    (h0 : P.cup (H1.mk a) (H1.mk b) = 0)
    (i) (hi : i ∈ localInertia F) :
    P.map (a i) (b (localFrob F)) = 0 := by
  obtain ⟨c, hc, e⟩ := (P.cup_eq_zero_iff _ _).mp h0
  simp only [ht, hb, Module.End.one_apply] at e
  have shift g h (h' : h ∈ localInertia F) : c (g*h) = c g + c h := by
    have j := e g h
    rw [hz h h', map_zero, sub_add_eq_add_sub, sub_eq_zero] at j
    exact j.symm.trans (add_comm ..)
  have c1 : c 1 = 0 := by simpa using shift 1 1 (Subgroup.one_mem _)
  have pow t (ht : t ∈ localInertia F) (m : ℕ) : c (t^m) = m • c t := by
    induction m with
    | zero => rw [_root_.pow_zero, c1, zero_smul]
    | succ m ih => rw [pow_succ, shift _ _ ht, ih, succ_nsmul]
  have wild t (ht : t ∈ localWild F) : c t = 0 := by
    obtain ⟨m, hm, e⟩ := exists_pow_wild hp ht
      ((hc.isOpen_preimage _ (isOpen_discrete {0})).mem_nhds c1)
    change c (t^m) = 0 at e
    rw [pow _ (localWild_le_inertia _ ht)] at e
    have d : (p.val^n).gcd m = 1 := (Padic.norm_natCast_eq_one_iff.mp hm).pow_left n
    simpa only [d, one_smul] using gcd_nsmul_eq_zero.mpr ⟨hk (c t), e⟩
  let f := localFrob F
  let t := f*i*f⁻¹
  let j := i ^ Nat.card (LocalRes F)
  have rel : t*f = f*i := inv_mul_cancel_right _ _
  have hw : j⁻¹ * t ∈ localWild F := frob_mul_mod_wild hi
  have eq : c t = c i := by
    rw [← mul_inv_cancel_left j t, shift _ _ (localWild_le_inertia _ hw), wild _ hw, add_zero, pow i hi]
    exact (nsmul_eq_nsmul_iff_modEq.mpr
      (he.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero (hk (c i))))).trans (one_smul ..)
  have ea : a t = a i := add_right_cancel (b := a f) (by
    rw [← plusA a ha, rel, plusA a ha, add_comm])
  rw [← ea, ← e, rel, eq, shift _ _ hi]
  abel

end

variable {S : Finset Primes}

open _root_.CategoryTheory CategoryTheory in
private lemma two {T : CRep ℤ (GalS ℚ S)} [DiscreteTopology T]
    {n : ℕ} [NeZero n] (c : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (r : Ref ℚ) (v w : SPlace ℚ S) (z : T.H 2)
    (zero : ∀ u : SPlace ℚ S, u ≠ v → u ≠ w → T.locAtH r u 2 z = 0) :
    T.locAtH r v 2 z = 0 ↔ T.locAtH r w 2 z = 0 := by
  classical
  let := Fintype.ofFinite (SPlace ℚ S)
  have solve (v : SPlace ℚ S)
      (h : ∀ u : SPlace ℚ S, u ≠ v → T.locAtH r u 2 z = 0) : T.locAtH r v 2 z = 0 := by
    have e u : T.localProj r u 2 (T.locH r 2 z) = T.locAtH r u 2 z :=
      ConcreteCategory.congr_hom (T.locH_proj r u 2) z
    have hh := T.sum_toCompactAt r 2 (T.locH r 2 z)
    rw [Fintype.sum_eq_single v, e, ((T.loc_exact₃ r 2).ex _).mpr ⟨z, rfl⟩] at hh
    · apply c.injective_toCompactAt hn r v; rwa [map_zero]
    · intro u hu; rw [e, h u hu, map_zero]
  constructor
  · intro h; refine solve w fun u hu => ?_
    by_cases he : u = v
    · subst u; exact h
    · exact zero u he hu
  · intro h; refine solve v fun u hu => ?_
    by_cases he : u = w
    · subst u; exact h
    · exact zero u hu he

private abbrev canon := Ref.canon ℚ
private abbrev atq (q : Primes) := Place.finite (ratPlace q)

variable {q : Primes}

private lemma trivial_loc (T : CRep ℤ (GalS ℚ S)) [DiscreteTopology T]
    (hi : ∀ g ∈ (ratPlace q).inertia, T.absGal.ρ g = 1)
    (hf : T.absGal.ρ (ratPlace q).arithFrob = 1) (g) :
    (T.loc canon (atq q)).ρ g = 1 := by
  let X := T.loc canon (atq q)
  refine LinearMap.ext fun x => ?_
  let v := ratPlace q
  change X.ρ g x = x
  refine GalAbs.local_induction (P := fun g : GalAbs v.Completion => X.ρ g x = x)
    g ?_ ?_ ?_ ?_
  · exact fun g hg => LinearMap.congr_fun (hi _ ⟨g, hg, rfl⟩) x
  · exact LinearMap.congr_fun hf x
  · intro a b ha hb
    rw [map_mul, Module.End.mul_apply, hb, ha]
  · exact isClosed_eq (continuous_ρ continuous_id' continuous_const) continuous_const

private lemma spot {A B T : CRep ℤ (GalS ℚ S)} [DiscreteTopology A] [DiscreteTopology T]
    (P : Pair A B T) (nd : P.map.Nondegenerate)
    (a : A.Z1) (b : B.Z1)
    (p : Primes) {n : ℕ} (c : T.absGal.IsCycl (p.val ^ n))
    (hq : q ≠ p) (he : q.val ≡ 1 [MOD p.val ^ n])
    (hi : ∀ g ∈ (ratPlace q).inertia, A.absGal.ρ g = 1)
    (hf : A.absGal.ρ (ratPlace q).arithFrob = 1)
    (hz : ∀ g ∈ (ratPlace q).inertia, b (GalS.proj ℚ S g) = 0) :
    T.locAtH canon (atq q) 2 (P.cup (H1.mk a) (H1.mk b)) = 0 ↔
      ∀ g ∈ (ratPlace q).inertia, P.map (a (GalS.proj ℚ S g))
        (b (GalS.proj ℚ S (ratPlace q).arithFrob)) = 0 := by
  let v := ratPlace q
  let Q := P.res (GalS.loc S canon (atq q))
  have ak := trivial_loc A hi hf
  have hp : ¬ q.val ∣ p.val :=
    fun h => hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h))
  have hc g (hg : cycMod ℚ (p.val ^ n) g = 1) : T.absGal.ρ g = 1 := by
    refine LinearMap.ext fun x => ?_
    rw [c.rho, hg, ← map_one (cycMod ℚ _), ← c.rho, map_one]
  have hh : ¬ v.p.val ∣ p.val ^ n := fun h => hp (q.prop.dvd_of_dvd_pow h)
  have tk := trivial_loc T (q := q) (fun g hg => hc _ (cycMod_inertia v hh hg)) (hc _
    (Units.ext ((cycMod_arithFrob v hh).trans
      (((ZMod.natCast_eq_natCast_iff ..).mpr he).trans (Nat.cast_one)))))
  have bk g : (B.loc canon (atq q)).ρ g = 1 := by
    refine LinearMap.ext fun y => eq_of_sub_eq_zero (nd.2 _ fun x => ?_)
    rw [map_sub, sub_eq_zero]
    have e := Q.comm g x y
    erw [ak, tk] at e
    exact e
  have res : (p.val : LocalRes v.Completion) ≠ 0 :=
    letI : CharP (LocalRes v.Completion) q.val := v.charP_localRes
    mt (CharP.cast_eq_zero_iff _ q.val _).mp hp
  have : Finite T := c.cyclic.finite
  rw [locAtH, ← P.cup_res, restH1_mk, restH1_mk]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact of_cup_zero (F := v.Completion) Q _ _ ak bk tk
      (fun g hg => hz _ ⟨g, hg, rfl⟩) p res c.cyclic.killed
      (by rw [v.card_localRes]; exact he) h i hi
  · intro h
    exact cup_zero_of (F := v.Completion) Q _ _ ak bk tk
      (fun g hg => hz _ ⟨g, hg, rfl⟩) (fun g hg => h _ ⟨g, hg, rfl⟩)

variable {R ι M : Type} [CommRing R] [TopologicalSpace R] [Tight R]
  [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M] [Finite M]
  {ρ : RepMat Γ ι R} {p : Primes} [Algebra ℤ_[p] R]

private lemma rotor_multiple {x : Γ → ι → M}
    (h : Ready S ρ) (hx : Plain S ρ x)
    (hq : q ≠ p) (hi : ∀ g ∈ (ratPlace q).inertia, ρ g = 1)
    {g} (hg : g ∈ (ratPlace q).inertia) :
    ∃ n : ℕ, x g = n • x (Brand.rotor p q) := by
  obtain ⟨a, ha⟩ := hx.1.affine_p_power p
  obtain ⟨n, e⟩ := Brand.rotor_pow _ _ hq hx.1.affine
    (hx.1.affine_lc h.continuous hx.2.1)
    (fun i h' => ⟨a, ha _ (by rw [pushM_apply, hi _ h', ← map_one ρ, ← pushM_apply, map_one])⟩) hg
  rw [← map_pow] at e
  refine ⟨n, (hx.1.eq_of_affine_eq e).trans ?_⟩
  clear e
  induction n with
  | zero => rw [_root_.pow_zero, hx.1.one, zero_smul]
  | succ n ih =>
    rw [pow_succ, hx.1, ih, map_pow, hi _ (Brand.rotor_mem ..), one_pow, one_act, succ_nsmul]

variable [Finite R]

omit [Finite M] in
private lemma rest_zero (h : Ready S ρ) (a : (vec h M).Z1) (s : Primes)
    (hw : ∃ v, Witness ρ (coords h M a) s v) :
    (vec h M).restH1 (GalS.loc S canon (atq s)) (H1.mk a) = 0 := by
  obtain ⟨v, hv⟩ := hw
  rw [restH1_mk, H1.mk_eq_zero_iff]
  exact ⟨v, ((witness_iff h M ..).mp hv).symm⟩

lemma raw_recip {r : Primes} (hp : p ∈ S) (h : Ready S ρ)
    {n : ℕ} (hk : (p.val : R)^n = 0)
    {x : Γ → ι → CharacterModule M} {y : Γ → ι → M}
    (hx : Plain S ρ x ∧ x qbarConj = 0)
    (hy : Plain S (twin p ρ) y ∧ Witness (twin p ρ) y p 0)
    (hl : ∀ s ∈ S, s ≠ p → s ≠ q → s ≠ r →
      (∃ v, Witness ρ x s v) ∨ ∃ v, Witness (twin p ρ) y s v)
    (hb : ∀ s, s = q ∨ s = r →
      s ∈ S ∧ s ≠ p ∧ s.val ≡ 1 [MOD p.val ^ n] ∧
      (∀ g ∈ (ratPlace s).inertia, ρ g = 1) ∧ ρ (ratPlace s).arithFrob = 1 ∧
      ∀ g ∈ (ratPlace s).inertia, y g = 0) :
    dot M (x (Brand.rotor p q)) (y (ratPlace q).arithFrob) = 0 ↔
    dot M (x (Brand.rotor p r)) (y (ratPlace r).arithFrob) = 0 := by
  have h' := ready_twin p hp h
  obtain ⟨a, rfl⟩ := coords_surjective h _ hx.1
  obtain ⟨b, rfl⟩ := coords_surjective h' _ hy.1
  obtain ⟨T, _, c⟩ := target_exists p hp n
  have := finite_chars M
  obtain ⟨P, nd, e⟩ := pairing p hp h M hk c
  let A := vec h (CharacterModule M)
  let x := coords h _ a
  let y := coords h' _ b
  let z := P.cup (H1.mk a) (H1.mk b)
  have crit s (hs : s = q ∨ s = r) :
      dot M (x (Brand.rotor p s)) (y (ratPlace s).arithFrob) = 0 ↔
      T.locAtH canon (atq s) 2 z = 0 := by
    obtain ⟨-, hq, he, hi, hf, hz⟩ := hb s hs
    have ha g (hg : ρ g = 1) : A.absGal.ρ g = 1 := LinearMap.ext fun t => by
      change act (ρ g) t = t
      rw [hg, one_act]
    rw [spot P nd a b p c hq he (fun g hg => ha _ (hi g hg)) (ha _ hf) hz]
    change _ ↔ ∀ g ∈ (ratPlace s).inertia, P.map (x g) (y (ratPlace s).arithFrob) = 0
    erw [← e, map_eq_zero_iff _ c.cyclic.injective_embed]
    constructor
    · intro h0 g hg
      obtain ⟨n, en⟩ := rotor_multiple h hx.1 hq hi hg
      have eq : (x g : A) = n • (x (Brand.rotor p s) : A) := en
      erw [eq, map_nsmul, LinearMap.smul_apply, h0, smul_zero]
    · exact fun hh => hh _ (Brand.rotor_mem ..)
  rw [crit q (.inl rfl), crit r (.inr rfl)]
  refine two c ((SupportedOn.prime hp).pow n) canon
    ⟨_, (hb q (.inl rfl)).1⟩ ⟨_, (hb r (.inr rfl)).1⟩ z ?_
  intro u hu hu'
  obtain ⟨_|⟨s, hs⟩, rfl⟩ := (SPlace.ratEquiv S).surjective u
  · change T.locAtH canon (.infinite ratInf) 2 z = 0
    unfold z
    rw [locAtH, ← P.cup_res, restH1_mk, (mirror_iff h _ _).mp hx.2, map_zero, map_zero]
    rfl
  · change T.locAtH canon (atq s) 2 z = 0
    unfold z
    rw [locAtH, ← P.cup_res]
    by_cases hp' : s = p
    · subst s
      rw [rest_zero h' b p ⟨_, hy.2⟩, map_zero]
    rcases hl s hs hp' (by rintro rfl; exact hu rfl) (by rintro rfl; exact hu' rfl) with hs|hs
    · rw [rest_zero h a s hs, map_zero]; rfl
    · rw [rest_zero h' b s hs, map_zero]

end GW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
