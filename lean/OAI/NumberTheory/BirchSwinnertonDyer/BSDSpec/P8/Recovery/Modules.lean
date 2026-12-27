module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite

/-! # Recovery for Tate modules, torsion modules -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
open BSD BSD.Common Abelian CategoryTheory
variable {m : Mark}

variable {R : Type} [CommRing R]

/-- A probe suited to the marking prime p. -/
structure Probe (R : Type) [CommRing R] (p : Nat.Primes) extends Stage R where
  nt {K : Base} [NumberField K] (A : AV K) :
    0 < A.dim → Nontrivial (obj A.spec.geom)
  unram {K : Base} [NumberField K] (A : AV K) (v : FPlace K) :
    v.p = p → A.GoodAt v → ∀ σ ∈ v.inertia, ∀ x, arrow (A.spec.act σ) x = x

variable (m) in
structure Quiet (P : Probe R m.p) {K : Base} (A : AV K) : Prop where
  le : m.J ≤ K.fixingSubgroup
  eq (d : K.fixingSubgroup) : (d : G) ∈ m.J → P.act A (galAxis K d) = 1

lemma Quiet.calm {K : Base} [NumberField K] {A : AV K}
    {P : Probe R m.p} (q : Quiet m P A)
    (M : Type) [Field M] [NumberField M] [Algebra K M] (k : Variant) :
    (P.frame M A k).Calm m := ⟨q.le,q.eq⟩

namespace Probe

def Same {p : Nat.Primes} (P : Probe R p) {F : Type} [Field F] (A B : Points F) : Prop :=
  ∃ f : P.W A ≃ₗ[R] P.W B, ∀ g x, f (P.arrow (A.act g) x) = P.arrow (B.act g) (f x)

variable (P : Probe R m.p)
variable {K : Base} [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra K M]
  {j : M →ₐ[K] Ω} {A : AV K} (h : Triple m j A.spec) (k : Variant)

lemma good (hg : GoodAt m A.spec)
    (g τ : G) (hτ : m.I τ) (d : K.fixingSubgroup) (hd : (d : G) = g⁻¹ * τ * g) :
    P.act A (galAxis K d) = 1 := by
  obtain ⟨v, hv⟩ := m.exists_above K g
  obtain ⟨σ, hσ⟩ := hv.inertia d τ hτ hd
  have atv : A.GoodAt v :=
    (good_spec A v).mp (hg _ ((Prolong.dvd_q_iff v _).mpr hv.prime.symm))
  have conj : _ ∈ (P.act A).ker := MonoidHom.mem_ker.mpr
    (AddMonoidHom.ext (P.unram A v hv.prime atv _ hσ))
  have n : (P.act A).ker.Normal := inferInstance
  have r := n.conj_mem _ conj σ⁻¹
  rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at r
  exact MonoidHom.mem_ker.mp r

lemma quiet (le : m.J ≤ K.fixingSubgroup) (hg : GoodAt m A.spec) :
    Quiet m P A := by
  let T := P.frame K A .full
  have sub : m.J ≤ T.coeff.ker.map K.fixingSubgroup.subtype :=
    m.le _ fun g τ hτ => by
      have h : g⁻¹ * τ * g ∈ m.J := by
        simpa using (inferInstance : m.J.Normal).conj_mem τ (m.iJ hτ) g⁻¹
      exact ⟨⟨_, le h⟩, P.good hg g τ hτ _ rfl, rfl⟩
  refine ⟨le, fun d hd => ?_⟩
  obtain ⟨g, hg, he⟩ := sub hd
  rw [← show g = d from Subtype.ext he]
  exact hg

lemma calm (le : m.J ≤ K.fixingSubgroup) (hg : GoodAt m A.spec) :
    (P.frame M A k).Calm m := (P.quiet le hg).calm _ _

include h in
lemma triangle : (P.frame M A k).Triangle m j where
  toCalm := P.calm k h.base.le h.good
  sym := h.cubic.symmetricExtension
  cubic := h.cubic
  nt := P.nt A (A.spec_dim ▸ h.pos)

lemma same {M' : Type} [Field M'] [NumberField M'] [Algebra K M'] {B : AV K} {k k'}
    {f : P.W (Out M A k).spec ≃ₗ[R] P.W (Out M' B k').spec}
    (hf : (P.frame M A k).Inter (P.frame M' B k') f.toAddEquiv)
    (p : (P.frame M A k).Pair m (P.frame M' B k')) :
    P.Same A.spec B.spec := by
  let e := P.proj M' B k' p.e'.a ∘ₗ f.toLinearMap ∘ₗ P.anti M A k p.e.a p.e.b
  refine ⟨(p.equiv hf).toLinearEquiv (map_smul e), fun σ x => ?_⟩
  obtain ⟨g, rfl⟩ := (galAxis K).surjective σ
  exact p.coeff_action hf g x

variable {K' : Base} [NumberField K'] {M' : Type} [Field M'] [NumberField M'] [Algebra K' M']
  {j' : M' →ₐ[K'] Ω} {B : AV K'} (h' : Triple m j' B.spec) (k' : Variant)
local notation "X" => GS.spec (AV.toGS (Out M A k))
local notation "Y" => GS.spec (AV.toGS (Out M' B k'))

include h h' in
lemma recovers (hf : P.Same X Y) : Answer j j' A.spec B.spec P.Same := by
  obtain ⟨f, hf⟩ := hf
  change (P.frame M A k).Inter (P.frame M' B k') f.toAddEquiv at hf
  have t := P.triangle h k
  have t' := P.triangle h' k'
  have hk := hf.base_eq t t'
  subst K'
  exact ⟨hf.image_eq t t', rfl, P.same hf (hf.pair t t').some⟩
end Probe

section
variable {K : Base} [NumberField K] (A : AV K) (v : FPlace K) (hv : A.GoodAt v)
include hv

lemma unram_tate (ℓ : Nat.Primes) (hℓ : ℓ ≠ v.p) (σ) (h : σ ∈ v.inertia)
    (x) : A.ρT ℓ σ x = x := by
  rw [MonoidHom.mem_ker.mp (A.unram_ρT v hv ℓ hℓ h)]
  rfl

lemma unram_torsion (n : ℕ) (hn : ¬ v.p.val ∣ n) (σ) (h : σ ∈ v.inertia)
    (x : A.spec.geom) (hx : n • x = 0) : A.spec.act σ x = x := by
  rw [← sub_eq_zero, ← AddMonoid.addOrderOf_eq_one_iff]
  by_contra hne
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd hne
  have kill (d : ℕ) (h : A.spec.act σ (d • x) = d • x) : ℓ ∣ d := by
    refine hd.trans (addOrderOf_dvd_of_nsmul_eq_zero ?_)
    rw [smul_sub, ← map_nsmul, h, sub_self]
  let l : Nat.Primes := ⟨ℓ, hℓ⟩
  have ne : l ≠ v.p := fun he => hn (he ▸ kill n (by rw [hx, map_zero]))
  apply Nat.not_dvd_ordCompl hℓ (show n ≠ 0 from fun e => hn (e.symm ▸ dvd_zero _))
  apply kill
  have : NeZero (l.val : K) := ⟨Nat.cast_ne_zero.mpr hℓ.ne_zero⟩
  obtain ⟨y, hy⟩ := A.surjective_proj l (n.factorization ℓ)
    ⟨(n / ℓ ^ n.factorization ℓ) • x, ntors.mem_iff.mpr (by
      rw [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self]
      exact hx)⟩
  rw [← show y _ = (n / ℓ ^ n.factorization ℓ) • x from congrArg Subtype.val hy]
  exact congr($(unram_tate A v hv l ne σ h y) (n.factorization ℓ))
end

variable {p : Nat.Primes}

@[instance_reducible] def tateProbe (ℓ : Nat.Primes) (hℓ : ℓ ≠ p) : Probe ℤ_[ℓ] p where
  toStage := .integral ℓ
  nt A ha := by
    apply Module.nontrivial_of_finrank_pos (R := ℤ_[ℓ])
    change 0 < Module.finrank _ (A.Tp ℓ)
    rw [GS.finrank_Tp]
    positivity
  unram A v hv hg := unram_tate A v hg ℓ (hv.symm ▸ hℓ)

@[instance_reducible] def rationalProbe (ℓ : Nat.Primes) (hℓ : ℓ ≠ p) : Probe ℚ_[ℓ] p where
  toStage := .rational ℓ
  nt A ha := by
    apply Module.nontrivial_of_finrank_pos (R := ℚ_[ℓ])
    change 0 < Module.finrank _ (A.Vp ℓ)
    rw [GS.finrank_Vp]
    positivity
  unram A v hv hg σ h x := by
    change A.ρV ℓ σ x = x
    induction x using _root_.TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul => rw [GS.ρV_tmul, unram_tate A v hg ℓ (hv.symm ▸ hℓ) σ h]

@[instance_reducible] def torsionProbe (n : ℕ) (hn : 1 < n) (hp : ¬ p.val ∣ n) : Probe (ZMod n) p where
  toStage := .torsion n
  nt {K} _ A ha := by
    have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    have : NeZero (n : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    change Nontrivial (ntors (A.pts (AlgebraicClosure K)) n)
    rw [← Finite.one_lt_card_iff_nontrivial, GS.card_ntors]
    exact one_lt_pow₀ hn (by positivity)
  unram A v hv hg σ h x :=
    Subtype.ext (unram_torsion A v hg n (hv.symm ▸ hp) σ h x.val x.property)

section
variable {F : Type} [Field F] (ℓ : Nat.Primes) (A B : Points F)

def tateCompare : Tate ℓ A.geom ≃+ tate A ℓ where
  toFun x := ⟨x.seq, x.zero', x.step'⟩
  invFun x := ⟨x, x.property.1, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma adic {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (ℓ : Nat.Primes)
    (f : Tate ℓ X ≃+ Tate ℓ Y) (a : ℤ_[ℓ]) (x) :
    f (a • x) = a • f x := by
  ext n
  rw [Tate.smul_apply, ← Tate.nsmul_apply, ← map_nsmul,
    ← sub_eq_zero, ← Tate.sub_apply, ← map_sub, Tate.apply_eq_zero_iff]
  obtain ⟨y, hy⟩ := (Tate.apply_eq_zero_iff (a • x - (PadicInt.toZModPow n a).val • x) n).mp
    (by rw [Tate.sub_apply, Tate.smul_apply, Tate.nsmul_apply, sub_self])
  exact ⟨f y, by rw [← map_nsmul, hy]⟩

lemma sameTorsion_iff (n : ℕ) (hn : 1 < n) (hp : ¬ p.val ∣ n) :
    SameTorsion n A B ↔ (torsionProbe n hn hp).Same A B := by
  constructor
  · rintro ⟨f,h⟩
    change (torsionProbe n hn hp).W A ≃+ (torsionProbe n hn hp).W B at f
    exact ⟨f.toLinearEquiv (map_smul (f.toAddMonoidHom.toZModLinearMap n)),h⟩
  · rintro ⟨f,h⟩
    exact ⟨f.toAddEquiv,h⟩

lemma sameTate_iff (hℓ : ℓ ≠ p) : SameTate ℓ A B ↔ (tateProbe ℓ hℓ).Same A B := by
  constructor
  · rintro ⟨f, h⟩
    let d := (tateCompare ℓ A).trans (f.trans (tateCompare ℓ B).symm)
    exact ⟨d.toLinearEquiv (adic ℓ d), fun g x =>
      congrArg (tateCompare ℓ B).symm (h g (tateCompare ℓ A x))⟩
  · rintro ⟨f, h⟩
    exact ⟨(tateCompare ℓ A).symm.trans (f.toAddEquiv.trans (tateCompare ℓ B)), fun g x =>
      congrArg (tateCompare ℓ B) (h g ((tateCompare ℓ A).symm x))⟩
end

variable {K : Base} [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra K M]
  {j : M →ₐ[K] Ω} {A : AV K} (h : Triple m j A.spec) (k : Variant)
variable {K' : Base} [NumberField K'] {M' : Type} [Field M'] [NumberField M'] [Algebra K' M']
  {j' : M' →ₐ[K'] Ω} {B : AV K'} (h' : Triple m j' B.spec) (k' : Variant)
local notation "X" => GS.spec (AV.toGS (Out M A k))
local notation "Y" => GS.spec (AV.toGS (Out M' B k'))

section
include h h'

lemma recover_tate (ℓ : Nat.Primes) (hℓ : ℓ ≠ m.p) (hf : SameTate ℓ X Y) :
    Answer j j' A.spec B.spec (SameTate ℓ) := by
  obtain ⟨hi, hk, ha⟩ := (tateProbe ℓ hℓ).recovers h k h' k' ((sameTate_iff _ _ _ hℓ).mp hf)
  exact ⟨hi, hk, (sameTate_iff _ _ _ hℓ).mpr ha⟩

lemma recover_torsion (n : ℕ) (hn : 1 < n) (hp : ¬ m.p.val ∣ n) (hf : SameTorsion n X Y) :
    Answer j j' A.spec B.spec (SameTorsion n) := by
  obtain ⟨hi,hk,ha⟩ := (torsionProbe n hn hp).recovers h k h' k' ((sameTorsion_iff _ _ n hn hp).mp hf)
  exact ⟨hi,hk,(sameTorsion_iff _ _ n hn hp).mpr ha⟩

end
namespace Probe.Same

variable {F : Type} [Field F] {P : Probe R p} {X₁ X₂ X₃ : Points F}

lemma trans (hf : P.Same X₁ X₂) (hg : P.Same X₂ X₃) : P.Same X₁ X₃ := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,hg⟩ := hg
  exact ⟨f.trans g, fun σ x => by rw [LinearEquiv.trans_apply, hf, hg]; rfl⟩

lemma of_iso {A B : AV F} (e : A.toGS ≅ B.toGS) : P.Same A.spec B.spec := by
  have inv {A B : AV F} (d : A.toGS ≅ B.toGS) (x : P.W A.spec) :
      P.arrow (d.inv.onPts _) (P.arrow (d.hom.onPts _) x) = x := by
    rw [P.chain, show (d.inv.onPts (AlgebraicClosure F)).comp (d.hom.onPts _) =
      (d.hom ≫ d.inv).onPts _ from rfl, d.hom_inv_id]
    exact congr($(P.id _) x)
  refine ⟨{ P.arrow (e.hom.onPts (AlgebraicClosure F)) with
      invFun := P.arrow (e.inv.onPts _)
      left_inv := inv e
      right_inv := inv e.symm }, fun g x => ?_⟩
  change P.arrow _ (P.arrow _ _) = P.arrow _ (P.arrow _ _)
  rw [P.chain,P.chain]
  exact congr($(P.rewrite _ _ (e.hom.onPts_smul g)) x)

end Probe.Same

namespace Probe

variable {P : Probe R p} {C : AV K}
local notation "X₁" => (Out M A Variant.full)
local notation "X₂" => (Out M C Variant.full)

/-- Transfer a coefficient equivalence to the full array. -/
lemma Same.push (h : P.Same A.spec C.spec) : P.Same (X₁).spec (X₂).spec := by
  let px (g : G) i := P.proj M A .full i ∘ₗ P.rep X₁ g
  let py (g : G) i := P.proj M C .full i ∘ₗ P.rep X₂ g
  let T := P.frame M A .full
  let U := P.frame M C .full
  obtain ⟨f,hf⟩ := h
  have eqn (r) (x) : f (T.coeff r x) = U.coeff r (f x) := hf _ _

  have all (x) : ∃ y, ∀ g i, py g i y = f (px g i x) := by
    refine U.assemble _ (fun r g i => ?_) (fun _ => P.contains_full _ _ _)
    change f (T.proj _ (T.act _ _)) = _
    rw [T.act_mul,T.equiv,eqn]; rfl
  choose t e using all

  have ext (x y) (h : ∀ g i, py g i x = py g i y) : x = y :=
    sub_eq_zero.mp (U.detect _ fun i g =>
      show py g i _ = 0 from (by rw [map_sub,h,sub_self]))
  let l : P.W (X₁).spec →ₗ[R] P.W (X₂).spec := {
    toFun := t
    map_add' x y := ext _ _ (by intros; simp only [map_add,e])
    map_smul' a x := ext _ _ (by intros; simp only [map_smul, e, RingHom.id_apply])
  }
  have bij : Function.Bijective l := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => T.detect x (fun i g => ?_)
      apply f.injective
      change f (px g i x) = _
      rw [← e, show t x = 0 from hx, map_zero, map_zero]
    · intro y
      obtain ⟨x,hx⟩ := T.assemble (fun g i => f.symm (py g i y)) (by
        intro r g i
        apply f.injective
        rw [eqn,f.apply_symm_apply,f.apply_symm_apply]
        change U.proj _ (U.act _ _) = _
        rw [U.act_mul,U.equiv]; rfl) (fun _ => P.contains_full _ _ _)
      exact ⟨x, ext _ _ (fun g i => (e x g i).trans
        ((congrArg f (hx g i)).trans (f.apply_symm_apply _)))⟩
  refine ⟨LinearEquiv.ofBijective l bij, fun σ x => ext _ _ (fun g i => ?_)⟩
  change py g i (t _) = _
  rw [e]
  change f (T.proj i (T.act g (T.act σ x))) = U.proj i (U.act g (U.act σ (t x)))
  rw [← T.act_mul, ← U.act_mul]
  exact (e x (g * σ) i).symm

end Probe

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
