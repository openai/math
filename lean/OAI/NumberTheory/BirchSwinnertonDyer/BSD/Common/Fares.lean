module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CentralDuality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CartierVp

/-!
# Taking fractions of Tate modules, especially the twisted dual

Taking a direct limit of A/pⁿ A by multiplication by p, represented
on given groups D ("Share"), e.g. A Tate module, D torsion points:
our convention for tensoring free modules with ℚp/ℤp. We identify
the character groups of the central duality as shares of the twisted
dual lattices, reduce the compact degree-three claims to such
character groups and apply this to two kinds of torus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

/-- `D` presented by fractions with coefficients in `A`. In applications
`A` is a free module over ℤ or ℤp, so this is tensor product with ℚp/ℤp
in direct-limit convention (and yields the expected pⁿ-torsion). -/
structure Share (p : Nat.Primes) (A D : Type) [AddCommGroup A] [AddCommGroup D] where
  q : ℕ → A →+ D
  step (n a) : p.val • q (n+1) a = q n a
  ker (n a) : q n a = 0 ↔ ∃ b, p.val^n • b = a
  tors (d : D) : ∃ n : ℕ, p.val^n • d = 0
  lift (n d) : p.val^n • d = 0 → ∃ a, q n a = d

namespace Share

variable {p : Nat.Primes} {A B C D E F : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  (s : Share p A D) (t : Share p B E) (u : Share p C F)

lemma killed (n a) : p.val^n • s.q n a = 0 := by
  rw [← map_nsmul,s.ker]
  exact ⟨_,rfl⟩

lemma cover (d) : ∃ n a, s.q n a = d :=
  (s.tors d).imp fun n => s.lift n d

lemma push (i : A →+ B) : ∃ j : D →+ E, ∀ n a, j (s.q n a) = t.q n (i a) :=
  union_extend _ s.cover (fun n => (t.q n).comp i)
    (by
      intro n a ha
      obtain ⟨x,rfl⟩ := (s.ker _ _).mp ha
      rw [map_nsmul]
      exact t.killed n _)
    (fun n a => ⟨p.val • a, by rw [map_nsmul,s.step], (map_nsmul ..).trans (t.step ..)⟩)

lemma push_ses (i : A →+ B) (g : B →+ C)
    (hi : Injective i) (he : Exact i g) (hg : Surjective g)
    (ht : ∀ (n : ℕ) (c : C), p.val^n • c = 0 → c = 0) :
    ∃ (j : D →+ E) (k : E →+ F), (∀ n a, j (s.q n a) = t.q n (i a)) ∧
      (∀ n b, k (t.q n b) = u.q n (g b)) ∧
      Injective j ∧ Exact j k ∧ Surjective k := by
  obtain ⟨j,hj⟩ := s.push t i
  obtain ⟨k,hk⟩ := t.push u g
  refine ⟨j,k,hj,hk,?_,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro d
    obtain ⟨n,a,rfl⟩ := s.cover d
    rw [hj,t.ker,s.ker]
    rintro ⟨b,hb⟩
    obtain ⟨a',rfl⟩ := (he b).mp (ht n _ (by rw [← map_nsmul,hb]; exact (he _).mpr ⟨_,rfl⟩))
    exact ⟨a',hi (by rw [map_nsmul,hb])⟩
  · intro e
    constructor
    · obtain ⟨n,b,rfl⟩ := t.cover e
      rw [hk,u.ker]
      rintro ⟨c,hc⟩
      obtain ⟨b',rfl⟩ := hg c
      obtain ⟨a,ha⟩ := (he (b - p.val^n • b')).mp (by rw [map_sub,map_nsmul,hc,sub_self])
      exact ⟨s.q n a,by rw [hj,ha,map_sub,map_nsmul,t.killed,sub_zero]⟩
    · rintro ⟨d,rfl⟩
      obtain ⟨n,a,rfl⟩ := s.cover d
      rw [hj,hk,(he _).mpr ⟨_,rfl⟩,map_zero]
  · intro f; obtain ⟨n,c,rfl⟩ := u.cover f
    obtain ⟨b,rfl⟩ := hg c
    exact ⟨_,hk _ _⟩

def pre (e : B ≃+ A) : Share p B D where
  q n := (s.q n).comp e.toAddMonoidHom
  step _ _ := s.step ..
  tors := s.tors
  lift n d h := by
    obtain ⟨a,ha⟩ := s.lift n d h
    obtain ⟨b,rfl⟩ := e.surjective a
    exact ⟨b,ha⟩
  ker n b := by
    show s.q n (e b) = 0 ↔ _
    rw [s.ker, e.surjective.exists]
    exact exists_congr fun a => by rw [← map_nsmul, e.injective.eq_iff]

open ModPow

include s in
lemma card_ntors (n : ℕ) : Nat.card (ntors D (p.val^n)) = Nat.card (ModPow p n A) := by
  let f := (s.q n).codRestrict (ntors D (p.val^n)) (s.killed n)
  let g := ModPow.lift p n f (fun a => Subtype.ext (s.killed n a))
  refine (Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)).symm
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨a,rfl⟩ := mk_surjective p n x
    intro h
    rw [mk_eq_zero,← s.ker]
    exact congrArg Subtype.val ((ModPow.lift_mk ..).symm.trans h)
  · intro d
    obtain ⟨a,ha⟩ := s.lift n d.val d.prop
    exact ⟨ModPow.mk p n a, (ModPow.lift_mk ..).trans (Subtype.ext ha)⟩

include s in
lemma ntors_eq (m : ℕ) (hm : m ≠ 0) :
    ntors D m = ntors D (p.val^padicValNat p m) := by
  let k := padicValNat p m
  obtain ⟨r,hr⟩ : p.val^k ∣ m := pow_padicValNat_dvd
  have h : ¬ p.val ∣ r := by
    intro hd
    have hpow : p.val^(k+1) ∣ m := by rw [pow_succ,hr]; exact mul_dvd_mul_left _ hd
    exact (Nat.not_succ_le_self k) ((padicValNat_dvd_iff_le hm).mp hpow)
  ext d
  change m • d = 0 ↔ p.val^k • d = 0
  calc
    _ ↔ r • (p.val^k • d) = 0 := by rw [← mul_smul,mul_comm,← hr]
    _ ↔ _ := by
      obtain ⟨n,hn⟩ := s.tors (p.val^k • d)
      constructor
      · intro hh
        have hg := ((p.prop.coprime_iff_not_dvd.mpr h).pow_left n).gcd_eq_one
        rw [← one_smul ℕ (p.val^k • d),← addOrderOf_dvd_iff_nsmul_eq_zero,← hg]
        exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
          (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh)
      · intro hh; rw [hh,smul_zero]

lemma card_one (h : Share p ℤ_[p] D) (m : ℕ) (hm : m ≠ 0) :
    Nat.card (ntors D m) = p.val^padicValNat p m := by
  rw [h.ntors_eq m hm,h.card_ntors,Nat.card_congr (FGP.modPowEquivCyc ..).toEquiv,FGP.cyc_card]

variable {ι : Type} (h : Share p (ι → ℤ_[p]) D)

include h

lemma card_pow [Finite ι] (n : ℕ) :
    Nat.card (ntors D (p.val^n)) = (p.val^n)^Nat.card ι := by
  rw [h.card_ntors,Nat.card_congr (piEquiv ..).toEquiv,Nat.card_fun,
    Nat.card_congr (FGP.modPowEquivCyc ..).toEquiv,FGP.cyc_card]

lemma card_int [Finite ι] (m : ℕ) (hm : m ≠ 0) :
    Nat.card (ntors D m) = (p.val^padicValNat p m)^Nat.card ι := by
  rw [h.ntors_eq m hm,h.card_pow]


def integral : Share p (ι → ℤ) D where
  q n := (h.q n).comp (AddMonoidHom.mk' (fun a i => (a i : ℤ_[p]))
    (fun _ _ => funext fun _ => Int.cast_add ..))
  step _ _ := h.step ..
  tors := h.tors
  lift n d hd := by
    obtain ⟨b,hb⟩ := h.lift n d hd
    have (i : ι) : ∃ (a : ℤ) (c : ℤ_[p]), p.val^n • c = b i - a := by
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (b i))
      exact ⟨(b i).appr n,c, by simpa [nsmul_eq_mul] using hc.symm⟩
    choose a c hc using this
    refine ⟨a,?_⟩
    show h.q n (fun i => (a i : ℤ_[p])) = d
    rw [← hb, eq_comm, ← sub_eq_zero, ← map_sub, h.ker]
    exact ⟨c,funext hc⟩
  ker n a := by
    rw [AddMonoidHom.comp_apply,h.ker]
    constructor
    · rintro ⟨b,hb⟩
      have tmp (i) : ∃ c : ℤ, p.val^n • c = a i := by
        have hbi : p.val^n • b i = (a i : ℤ_[p]) := congrFun hb i
        have h0 : (a i : ZMod (p.val^n)) = 0 := by
          rw [← map_intCast (PadicInt.toZModPow n), ← hbi,map_nsmul,nsmul_eq_mul,
            ZMod.natCast_self,zero_mul]
        obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h0
        exact ⟨c,by rw [nsmul_eq_mul,hc]⟩
      choose c hc using tmp
      exact ⟨c,funext hc⟩
    · rintro ⟨b,rfl⟩
      rw [map_nsmul]
      exact ⟨_,rfl⟩

lemma integral_q (n a) : h.integral.q n a = h.q n (fun i => (a i : ℤ_[p])) := rfl

end Share

namespace QModZ

/-- Dualizing, pⁿ-torsion becomes reduction mod pⁿ. -/
lemma card_dual_modPow {D : Type} [AddCommGroup D] (p : Nat.Primes) (n : ℕ)
    [Finite (ntors D (p.val^n))] :
    Nat.card (ModPow p n (Dual D)) = Nat.card (ntors D (p.val^n)) := by
  let j := (ntors D (p.val^n)).subtype
  let f := nsmulAddMonoidHom (α := D) (p.val^n)
  have h : Exact j f := fun d =>
    ⟨fun h => ⟨⟨d,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.prop⟩
  have hf : Exact (fun a => p.val^n • a) (dual j) := by
    convert dual_exact _ _ h using 1
    ext a d
    exact (map_nsmul a _ _).symm
  let g := ModPow.lift p n (dual j) (fun a => by rw [← map_nsmul]; exact (hf _).mpr ⟨_,rfl⟩)
  rw [Nat.card_congr (Equiv.ofBijective g ?_),card_dual]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    induction x
    dsimp only [g]
    rw [ModPow.lift_mk,ModPow.mk_eq_zero]
    exact (hf _).mp
  · intro c
    obtain ⟨a,rfl⟩ := dual_surjective j Subtype.val_injective c
    exact ⟨ModPow.mk p n a,ModPow.lift_mk ..⟩

end QModZ

namespace Share

variable {p : Nat.Primes}
abbrev pri (E : Type) [AddCommGroup E] (p : Nat.Primes) :=
  AddCommGroup.primaryComponent E p.val

section

variable {A E : Type} [AddCommGroup A] [Module ℤ_[p] A] [AddCommGroup E]
  (s : Share p A (AddCommGroup.primaryComponent E p.val))
  (T : Type) [AddCommGroup T] [Module ℤ_[p] T]

def along (n : ℕ) :
    (T →ₗ[ℤ_[p]] A) →+ AddCommGroup.primaryComponent (T →+ E) p.val :=
  AddMonoidHom.mk'
    (fun f => ⟨(pri E p).subtype.comp ((s.q n).comp f.toAddMonoidHom), n,
      DFunLike.ext _ _ fun t => congrArg Subtype.val (s.killed n (f t))⟩)
    (fun f g => Subtype.ext (DFunLike.ext _ _ fun t =>
      congrArg Subtype.val (map_add (s.q n) (f t) (g t))))


variable [Module.Projective ℤ_[p] T]

lemma along_lift (n : ℕ) (d : pri (T →+ E) p) (hd : p.val^n • d = 0) :
    ∃ f, s.along T n f = d := by
  have hex (t : T) : ∃ a, (s.q n a).val = d.val t :=
    let hz : p.val^n • d.val t = 0 := DFunLike.congr_fun (congrArg Subtype.val hd) t
    (s.lift n ⟨_,n,hz⟩ (Subtype.ext hz)).imp fun _ => congrArg Subtype.val
  choose a ha using hex
  let g : T →+ ModPow p n A :=
    AddMonoidHom.mk' (fun t => ModPow.mk p n (a t)) (fun t t' => by
      rw [← map_add,ModPow.mk_eq_mk,← s.ker,map_sub,map_add,sub_eq_zero]
      refine Subtype.ext ((ha _).trans ?_)
      rw [map_add,← ha,← ha]; rfl)
  let g' : T →ₗ[ℤ_[p]] ModPow p n A := { g with map_smul' := ModPow.map_smul_to g }
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (ModPow.mkₗ p n) g' (ModPow.mkₗ_surjective p n)
  refine ⟨f,Subtype.ext (DFunLike.ext _ _ fun t => ?_)⟩
  have h : ModPow.mk p n (f t) = ModPow.mk p n (a t) := DFunLike.congr_fun hf t
  rw [ModPow.mk_eq_mk,← s.ker,map_sub,sub_eq_zero] at h
  exact (congrArg Subtype.val h).trans (ha t)

def linear :
    Share p (T →ₗ[ℤ_[p]] A) (AddCommGroup.primaryComponent (T →+ E) p.val) where
  q := s.along T
  step n f := Subtype.ext (DFunLike.ext _ _ fun t => congrArg Subtype.val (s.step n (f t)))
  tors d := d.prop.imp fun _ => Subtype.ext
  lift := s.along_lift T
  ker n f := by
    let m := p.val^n • (LinearMap.id : A →ₗ[ℤ_[p]] A)
    constructor
    · intro h
      have hr (t) : f t ∈ m.range := (s.ker _ _).mp
        (Subtype.ext (DFunLike.congr_fun (congrArg Subtype.val h) t))
      obtain ⟨b,hb⟩ := Module.projective_lifting_property m.rangeRestrict
        (f.codRestrict _ hr) (LinearMap.surjective_rangeRestrict m)
      exact ⟨b,LinearMap.ext fun t => congrArg Subtype.val (DFunLike.congr_fun hb t)⟩
    · rintro ⟨b,rfl⟩
      rw [map_nsmul]
      exact Subtype.ext (DFunLike.ext _ _ fun t => congrArg Subtype.val (s.killed n (b t)))

end


def tate {A : Type} [AddCommGroup A] (h : Surjective (fun a : A => p.val • a)) :
    Share p (Tate p A) (AddCommGroup.primaryComponent A p.val) where
  q n := AddMonoidHom.mk' (fun a => ⟨a n,n,a.pow_smul n⟩) (fun _ _ => rfl)
  step n a := Subtype.ext (a.step n)
  ker n a := Subtype.ext_iff.trans (a.apply_eq_zero_iff n)
  tors d := d.prop.imp fun _ => Subtype.ext
  lift n d hd := by
    obtain ⟨a,ha⟩ := Tate.proj_surjective h n ⟨d.val,congrArg Subtype.val hd⟩
    replace ha := congrArg Subtype.val ha
    exact ⟨a,Subtype.ext ha⟩

end Share

open scoped BSD.ModuleTop
open _root_.CategoryTheory CategoryTheory

namespace CRep

variable {p : Nat.Primes} {K : Type} [Field K] [CharZero K]

open GS

section
variable (T : CRep ℤ_[p] (GalAbs K))
    [Module.Finite ℤ_[p] T] [IsModuleTopology ℤ_[p] T] [Module.Free ℤ_[p] T]

abbrev tilted := T.linHom ((Gm K).TpRep p)

/-- (Twisted dual lattice) ⊗ ℚp/ℤp = bounded characters. -/
def fareShare : Share p T.tilted T.fare :=
  (Share.tate ((Gm K).surjective_nsmul_ac p)).linear T

lemma fareShare_act (σ n f) :
    T.fareAct σ (T.fareShare.q n f) = T.fareShare.q n (T.tilted.ρ σ f) := by
  rfl

end


section
variable [NumberField K] [Places K] {S : Finset Nat.Primes} (hp : p ∈ S)
    (M : CRep ℤ_[p] (GalS K S))
    [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
    (r : Ref K) {T : CRep ℤ_[p] (GalAbs K)} (e : M.absGal ≅ T)
include hp e

omit [CharZero K] in
lemma fareInv_finite (k : ℕ) (hk : k ≠ 0) (h : Nat.card T.fareInv = k) :
    Nat.card (M.Hc r 3) = k := by
  obtain ⟨E,_⟩ := Central.duality hp M e r
  have : Finite T.fareInv := Nat.finite_of_card_ne_zero (h ▸ hk)
  rw [Nat.card_congr E.toEquiv,QModZ.card_dual,h]

omit [CharZero K] in
lemma fareInv_trivial {ι : Type} [Finite ι] (s : Share p (ι → ℤ_[p]) T.fare)
    (h : ∀ x, x ∈ T.fareInv) (n : ℕ) :
    Nat.card (ModPow p n (M.Hc r 3)) = (p.val^n)^Nat.card ι := by
  let f : T.fareInv ≃+ T.fare :=
    AddEquiv.ofBijective _ ⟨T.fareInv.subtype_injective,fun x => ⟨⟨x,h x⟩,rfl⟩⟩
  obtain ⟨E,_⟩ := Central.duality hp M e r
  let g := QModZ.dual f.symm.toAddMonoidHom
  have hg : Bijective g := ⟨QModZ.dual_injective _ f.symm.surjective,
    QModZ.dual_surjective _ f.symm.injective⟩
  have : Finite (ntors T.fare (p.val^n)) :=
    Nat.finite_of_card_ne_zero (by
      rw [s.card_pow]
      exact pow_ne_zero _ (pow_ne_zero _ p.prop.ne_zero))
  rw [Nat.card_congr (ModPow.mapEquiv p n (E.trans (AddEquiv.ofBijective g hg))).toEquiv,
    QModZ.card_dual_modPow,s.card_pow]

end

section

variable (ι : Type) [Finite ι]
local notation "T" => (TpRep (splitTorus K ι) p)

lemma fareInv_torus :
    Nonempty (Share p (ι → ℤ_[p]) (T).fare) ∧ ∀ x, x ∈ (T).fareInv := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨π,hπ⟩ := Cartier.torus (K := K) (ι := ι) p
  let e := LinearEquiv.ofBijective π.hom hπ
  refine ⟨⟨(T).fareShare.pre e.toAddEquiv.symm⟩,fun x σ => ?_⟩
  obtain ⟨n,f,rfl⟩ := (T).fareShare.cover x
  rw [fareShare_act]
  exact congrArg _ (hπ.1 (π.comm σ f))

end


section
variable (T : CRep ℤ_[p] (GalAbs K))
    [Module.Finite ℤ_[p] T] [IsModuleTopology ℤ_[p] T] [Module.Free ℤ_[p] T]

lemma fareInv_sign (e : T ≃ₗ[ℤ_[p]] ℤ_[p]) (χ : GalAbs K → ℤ)
    (h : ∀ σ x, T.ρ σ x = ((χ σ : ℤ_[p]) * (cyc K p σ).val) • x)
    (sgn : ∀ σ, χ σ = 1 ∨ χ σ = -1) (sg : ∃ σ, χ σ = -1) :
    Nat.card T.fareInv = p.val ^ padicValNat p 2 := by
  have ht (σ) (f : T.tilted) : T.tilted.ρ σ f = χ σ⁻¹ • f := by
    refine LinearMap.ext fun x => ?_
    show (Gm K).ρT p σ (f (T.ρ σ⁻¹ x)) = χ σ⁻¹ • f x
    rw [Gm.ρT_cyc,h,map_smul,← mul_smul,mul_left_comm,map_inv,
      Units.mul_inv,mul_one,Int.cast_smul_eq_zsmul]
  have hc (σ x) : T.fareAct σ x = χ σ⁻¹ • x := by
    obtain ⟨n,f,rfl⟩ := T.fareShare.cover x
    rw [fareShare_act,ht,map_zsmul]
  have hv : T.fareInv = ntors T.fare 2 := by
    ext x
    show (∀ σ, T.fareAct σ x = x) ↔ (2:ℕ) • x = 0
    rw [two_nsmul,← neg_eq_iff_add_eq_zero]
    constructor
    · intro hx
      obtain ⟨σ,hσ⟩ := sg
      have hx := hx σ⁻¹
      rwa [hc,inv_inv,hσ,neg_smul,one_smul] at hx
    · intro hx σ
      rw [hc]
      rcases sgn σ⁻¹ with hs|hs
      · rw [hs,one_smul]
      · rw [hs,neg_smul,one_smul,hx]
  obtain ⟨x,hx⟩ := Gm.exists_gen K p
  let w := (LinearEquiv.arrowCongr e (Gm.genT hx).symm).trans (LinearMap.ringLmapEquivSelf ..)
  rw [hv]
  exact Share.card_one (T.fareShare.pre w.symm.toAddEquiv) 2 (by decide)

end
end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
