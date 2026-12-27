module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rachis.Rachis

/-!
# An integral dlog via the first graded piece
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section

namespace Wet

variable (J : Set (Zephyr p))

/-- Invariant integers. -/
def base : Subring (Sea p) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∀ g : J, g.val • x = x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := ⟨(localSubring (Sea p)).add_mem _ _ hx.1 hy.1, by
    intro g; rw [smul_add,hx.2 g,hy.2 g]⟩
  neg_mem' hx := ⟨(norm_neg _).trans_le hx.1, by intro g; rw [smul_neg,hx.2 g]⟩
  mul_mem' hx hy := ⟨(localSubring (Sea p)).mul_mem _ _ hx.1 hy.1, by
    intro g; rw [smul_mul',hx.2 g,hy.2 g]⟩

variable {J}

lemma unit {x : base J} (hx : ‖(x : Sea p)‖ = 1) : IsUnit x := by
  have ne : (x : Sea p) ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  have h : (x : Sea p)⁻¹ ∈ base J := by
    refine ⟨by rw [norm_inv,hx,inv_one],fun g => ?_⟩
    rw [smul_inv'', x.property.2 g]
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,h⟩,Subtype.ext (mul_inv_cancel₀ ne)⟩

variable (J)
variable (n : ℕ)

instance : Algebra (base J) (Zinc p n) :=
  ((Zinc.quotient n).comp <| (base J).subtype.codRestrict _ (fun x => x.property.1)).toAlgebra

lemma pinch (x : base J) (y : Zinc p n) :
    x • y = snip n x.val * y := by
  rw [snip_eq _ _ x.property.1]; rfl

def walls : Submodule (base J) (J → Zinc p n) where
  carrier := {f | ∃ b, ∀ g : J, f g = Zinc.chi n g * (g.val • b) - b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨b,h⟩ ⟨c,k⟩
    exact ⟨b+c,fun g => by rw [Pi.add_apply,h,k,smul_add,mul_add]; abel⟩
  smul_mem' := by
    rintro x _ ⟨b,h⟩
    exact ⟨x • b,fun g => by
      rw [Pi.smul_apply,h,pinch,pinch,smul_mul',smul_snip,x.property.2 g]; ring⟩

abbrev M := (J → Zinc p n) ⧸ walls J n

variable {J n}

def classOf : (J → Zinc p n) →ₗ[base J] M J n := (walls J n).mkQ

lemma agree (a b : J → Zinc p n) : classOf a = classOf b ↔
    ∃ e, ∀ g : J, a g - b g = Zinc.chi n g * (g.val • e) - e :=
  Submodule.Quotient.eq _

lemma killed (k : ℕ) (hk : p.val ^ n ∣ k) (m : M J n) : k • m = 0 := by
  obtain ⟨a,h⟩ := (walls J n).mkQ_surjective m
  change classOf a = m at h
  have hh : (k : Zinc p n) = 0 := by
    obtain ⟨t,rfl⟩ := hk
    rw [Nat.cast_mul,Zinc.natCast_eq_zero,zero_mul]
  have : k • a = 0 := funext fun g => by
    rw [Pi.smul_apply,nsmul_eq_mul,hh,zero_mul]; rfl
  rw [← h, ← map_nsmul,this,map_zero]

variable (Φ : Sea p ≃+* ℂ) (n : ℕ)

def k (x : Sea p) : M J n :=
  classOf (fun g => snip n (thorn Φ) * kappa Φ n x g)

def d (x : base J) : M J n := x • k Φ n x

section
open Rachis

def diff (a : A p) : J → Zinc p n :=
  fun g => rho Φ n (move g a - a)

lemma bound_zero {x : base J} {a : A p} (ha : θ a = x) (g : J) :
    θ (move g a - a) = 0 := by rw [map_sub,theta_move,ha,x.property.2 g,sub_self]

variable (clear : ∀ g : J, g.val • thorn Φ = thorn Φ)
include clear

lemma via_lift (x : base J) {a : A p} (ha : θ a = x) :
    d Φ n x = classOf (diff Φ n a) := by
  obtain ⟨y,hy⟩ := theta_surj (x := bud n x.val) (by
    by_contra! h
    have hh := one_lt_pow₀ h (NeZero.ne (p.val ^ n))
    rw [← norm_pow,bud_pow] at hh
    exact hh.not_ge x.property.1)
  let b := y ^ (p.val ^ n)
  have hb : θ b = x := by rw [map_pow,hy,bud_pow]
  trans classOf (diff Φ n b)
  · rw [d,k, ← map_smul]
    congr 1
    funext g
    have e : θ (move g y) = tooth Φ (tag Φ n x g) * θ y := by
      rw [theta_move,hy]
      by_cases hx : (x : Sea p) = 0
      · have : bud n x.val = 0 := eq_zero_of_pow_eq_zero ((bud_pow n _).trans hx)
        rw [this,smul_zero,mul_zero]
      · exact tag_root _ _ hx (x.property.2 g)
    rw [Pi.smul_apply,pinch,diff, map_pow,rho_kummer Φ n _ e,θn_eq,hb,mul_comm]
    rfl
  have h : θ (b-a) = 0 := by rw [map_sub,hb,ha,sub_self]
  refine (agree ..).mpr ⟨rho Φ n (b-a),fun g => ?_⟩
  rw [diff,diff, ← rho_sub _ _ (bound_zero hb g) (bound_zero ha g),
    ← cov _ _ _ (clear g) h,
    ← rho_sub _ _ (by rw [theta_move,h,smul_zero]) h, map_sub]
  congr 1; abel

lemma d_add (x y : base J) : d Φ n (x+y) = d Φ n x + d Φ n y := by
  obtain ⟨a,ha⟩ := theta_surj x.property.1
  obtain ⟨b,hb⟩ := theta_surj y.property.1
  have hh : θ (a+b) = ↑(x+y) := by rw [map_add,ha,hb]; rfl
  rw [via_lift _ _ clear _ hh,via_lift _ _ clear _ ha,via_lift _ _ clear _ hb, ← map_add]
  congr 1
  funext g
  rw [Pi.add_apply,diff,diff,diff, ← rho_add _ _ (bound_zero ha g) (bound_zero hb g), map_add]
  congr 1; abel

lemma d_mul (x y : base J) : d Φ n (x*y) = x • d Φ n y + y • d Φ n x := by
  obtain ⟨a,ha⟩ := theta_surj x.property.1
  obtain ⟨b,hb⟩ := theta_surj y.property.1
  have hh : θ (a*b) = ↑(x*y) := by rw [map_mul,ha,hb]; rfl
  rw [via_lift _ _ clear _ hh,via_lift _ _ clear _ ha,via_lift _ _ clear _ hb,
    ← map_smul, ← map_smul, ← map_add]
  congr 1
  funext g
  have e : move g (a*b) - a*b = (move g b - b)*a + (move g a - a)*move g b := by rw [map_mul]; ring

  rw [diff,e,rho_add _ _ (by rw [map_mul,bound_zero hb g,zero_mul])
    (by rw [map_mul,bound_zero ha g,zero_mul]), rho_mul _ _ (bound_zero hb g),
    rho_mul _ _ (bound_zero ha g),θn_eq,θn_eq,theta_move,hb,y.property.2 g,ha,
    Pi.add_apply, Pi.smul_apply,Pi.smul_apply,pinch,pinch,diff,diff]
  ring

lemma d_one : d Φ n (1 : base J) = 0 := by
  simpa using d_mul Φ n clear 1 1

end

/-- The dlog derivation on invariant integers. -/
def D (clear : ∀ g : J, g.val • thorn Φ = thorn Φ) :
    Derivation ℤ (base J) (M J n) :=
  Derivation.mk'
    (AddMonoidHom.mk' _ (d_add Φ n clear)).toIntLinearMap
    (d_mul Φ n clear)

lemma D_apply (clear : ∀ g : J, g.val • thorn Φ = thorn Φ) (x : base J) :
    D Φ n clear x = x • k Φ n x := rfl

lemma k_read {x y : Sea p} {a : base J} (h : k Φ n x = a • k (J := J) Φ n y) :
    ∃ b : Zinc p n, ∀ g : J,
      snip n (thorn Φ) * (kappa Φ n x g - snip n a * kappa Φ n y g) =
        Zinc.chi n g * (g.val • b) - b := by
  rw [k,k, ← map_smul, agree] at h
  obtain ⟨b,h⟩ := h
  refine ⟨b, fun g => ?_⟩
  rw [← h,Pi.smul_apply,pinch]; ring

end Wet

section PBasis

variable {R : Type*} [CommRing R] {X : R} {q n : ℕ}

/-- A p-basis generation condition at one digit. -/
def Seeded (q : ℕ) (X : R) : Prop :=
  ∀ a : R, ∃ (b : Fin q → R) (c : R),
    a = (∑ i : Fin q, X^(i : ℕ) * (b i)^q) + q * c

lemma Seeded.lift {S : Subring R} {x a : S}
    {b : Fin q → S} {c : S}
    (h : a.val = q * c.val + ∑ i, (b i).val ^ q * x.val ^ i.val) :
    a = (∑ i : Fin q, x ^ i.val * b i ^ q) + q * c := by
  apply Subtype.ext
  simpa [add_comm,mul_comm] using h

variable {M : Type*} [AddCommGroup M]

lemma Seeded.kill [Module R M] (h : Seeded q X)
    (D : Derivation ℤ R M) (hx : D X = 0) (hkill : ∀ y : M, (q^n) • y = 0)
    (a : R) : D a = 0 := by
  suffices ∀ i, i ≤ n → ∀ a, (q^i) • D a = 0 by simpa using this 0 (Nat.zero_le _) a
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact fun _ => hkill _
  | of_succ i _ ih =>
    intro a
    obtain ⟨b,c,rfl⟩ := h a
    rw [← nsmul_eq_mul,map_add,map_sum,map_nsmul,smul_add,← mul_smul,← pow_succ,ih,
      add_zero,Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [D.leibniz,D.leibniz_pow,D.leibniz_pow,hx,smul_zero,smul_zero,smul_zero,add_zero,
      smul_comm (q^i) (X^_), ← mul_smul, ← pow_succ,smul_comm (q ^ (i+1)), ih,
      smul_zero,smul_zero]

lemma Seeded.chain {S : Type*} [CommRing S] [Module S M] (h : Seeded q X)
    (D : Derivation ℤ S M) (f : R →+* S)
    (hkill : ∀ y : M, (q^n) • y = 0)
    (e : R → M)
    (ea : ∀ a b, e (a+b) = e a + e b)
    (em : ∀ a b, e (a*b) = f a • e b + f b • e a)
    (hx : D (f X) = e X)
    (a : R) : D (f a) = e a := by
  let := Module.compHom M f
  let d₀ : Derivation ℤ R M :=
    Derivation.mk' (AddMonoidHom.mk' (fun a => D (f a)) (by
      intro a b; rw [map_add,map_add])).toIntLinearMap (by
        intro a b
        change D (f (a*b)) = _
        rw [map_mul,D.leibniz]; rfl)
  let d₁ : Derivation ℤ R M := Derivation.mk' (AddMonoidHom.mk' e ea).toIntLinearMap em
  exact sub_eq_zero.mp (h.kill (d₀-d₁) (sub_eq_zero.mpr hx) hkill a)

end PBasis
end

/-!
## Reading the vertical dlog from a certificate
-/

section

namespace Rift

lemma seeded_calm : Seeded p.val (⟨X,X_rim⟩ : calm p) := by
  intro a
  obtain ⟨b,c,hb,hc,fb,fc,h⟩ := pBasis_fixed a.val a.property.1 fun _ => a.property.2 _ trivial
  refine ⟨fun i => ⟨_,hb i,fun g _ => fb i g⟩, ⟨_,hc,fun g _ => fc g⟩, Seeded.lift h⟩

variable {L : ℕ} {J : Set (Gp p)}

def calmPull (hL : 0 < L) : calm p →+* rim J :=
  ((pull hL).toRingHom.comp (calm p).subtype).codRestrict _ fun a =>
    rim_pull (calm_le a.property) _

end Rift

namespace Rod

open Wet Rift

variable {Φ : Sea p ≃+* ℂ} {J : Set (Gp p)} {H : Set (Zephyr p)}
  (clear : ∀ g : H, g.val • thorn Φ = thorn Φ)
  (f : rim J →+* base H)
  (hf : ∀ a, ‖(f a).val‖ = ‖a.val‖)
  {n L : ℕ} (hdvd : p.val ^ n ∣ L)
include hdvd

lemma vanish (hL : 0 < L) (a : calm p) :
    D Φ n clear (f (calmPull hL a)) = 0 := by
  refine seeded_calm.chain (D Φ n clear) (f.comp (calmPull hL))
    (n := n) (killed _ dvd_rfl) (fun _ => 0) (by simp) (by simp) ?_ a
  have e : calmPull hL ⟨X,X_rim⟩ = (⟨X,X_rim⟩ : rim J) ^ L := Subtype.ext (pull_X hL)
  rw [RingHom.comp_apply,e,map_pow,Derivation.leibniz_pow]
  exact killed _ hdvd _

variable {x a d : Rift p}
include hf

lemma calculate (hx : x ∈ rim J) (h : Whorl L x a d) :
    D Φ n clear (f ⟨a,(h.mem hx).1⟩) =
      f ⟨d,(h.mem hx).2⟩ • k Φ n (f ⟨x,hx⟩) := by
  let F (a d : rim J) := D Φ n clear (f a) =
    f d • k Φ n (f ⟨x,hx⟩)
  have add (A B a b : rim J) (i : F A a) (j : F B b) : F (A+B) (a+b) := by
    unfold F; rw [map_add,map_add,map_add,i,j,add_smul]
  have mul (A B a b : rim J) (i : F A a) (j : F B b) : F (A*B) (a*B+A*b) := by
    unfold F
    rw [map_mul,Derivation.leibniz,i,j,map_add,map_mul,map_mul,add_smul,add_comm,
      ← mul_smul, ← mul_smul,mul_comm (f B)]
  have cancel (A B a b : rim J) (hn : ‖B.val‖ = 1)
      (i : F B b) (j : F (A*B) (a*B+A*b)) : F A a := by
    unfold F at j ⊢
    rw [map_mul,Derivation.leibniz,i,map_add,map_mul,map_mul,add_smul,add_comm,
      mul_smul (f A),add_left_inj,mul_comm (f a),mul_smul] at j
    exact (unit ((hf B).trans hn)).smul_left_cancel.mp j

  change F ⟨a,(h.mem hx).1⟩ ⟨d,(h.mem hx).2⟩
  induction h with
  | pulse => exact D_apply ..
  | @quiet hL a b ha hb =>
    change F (calmPull hL ⟨a,ha⟩) ((L : rim J) * calmPull hL ⟨b,hb⟩)
    unfold F; rw [vanish _ _ hdvd,map_mul,map_natCast,mul_smul,Nat.cast_smul_eq_nsmul,
      killed _ hdvd]
  | add _ _ i j => exact add _ _ _ _ i j
  | mul _ _ i j => exact mul _ _ _ _ i j
  | cancel _ hn _ i j => exact cancel _ _ _ _ hn i j

include clear
lemma finish (hx : x ∈ rim J) (ha : a ∈ rim J) (hd : d ∈ rim J)
    (hn : ‖a‖ = 1) (h : Whorl L x a (a*d)) :
    ∃ b : Zinc p n, ∀ g : H,
      snip n (thorn Φ) *
        (kappa Φ n (f ⟨a,ha⟩) g - snip n (f ⟨d,hd⟩) * kappa Φ n (f ⟨x,hx⟩) g) =
        Zinc.chi n g * (g.val • b) - b := by
  apply k_read
  apply (unit (x := f ⟨a,ha⟩) ((hf _).trans hn)).smul_left_cancel.mp
  rw [← mul_smul, ← map_mul, ← D_apply Φ n clear]
  exact calculate clear f hf hdvd hx h

end Rod

open Wet Rift

lemma Rod.vertical (Φ : Sea p ≃+* ℂ) {L n j : ℕ}
    {x a d : Rift p} (h : Whorl L x a (a*d))
    (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = 1) (hL : p.val ^ n ∣ L)
    {t : Sea p} (ht : t ^ (p.val ^ j) = Sea.S p) :
    Vertical Φ n j
      (pour (NeZero.pos _) ht x)
      (pour (NeZero.pos _) ht a)
      (pour (NeZero.pos _) ht d) := by
  let r := pour (NeZero.pos _) ht
  have inj : Function.Injective r := by
    intro a b h
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← norm_pour (NeZero.pos _) ht, map_sub,h,sub_self,norm_zero]
  let H : Set (Zephyr p) :=
    {g | g • thorn Φ = thorn Φ ∧ g • t = t ∧ g • r x = r x}
  let J : Set (Gp p) := Zephyr.res '' H
  let f : rim J →+* base H :=
    (r.toRingHom.comp (rim J).subtype).codRestrict _ fun z =>
      ⟨(norm_pour ..).trans_le z.property.1, fun g =>
        (smul_pour _ _ g ht g.property.2.1 z.val).trans (congrArg r
          (z.property.2 _ ⟨g,g.property,rfl⟩))⟩
  have hx' : x ∈ rim J := by
    refine ⟨hx,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact inj ((smul_pour _ _ g ht hg.2.1 x).symm.trans hg.2.2)

  obtain ⟨ha',had⟩ := h.mem hx'
  rw [mul_comm] at had
  obtain ⟨b,hb⟩ := finish (Φ := Φ) (fun g => g.property.1) f (fun _ => norm_pour ..)
    hL hx' ha' (rim_cancel ha' ha had) ha h
  exact ⟨b,fun g hg ht' hx'' _ _ => hb ⟨g,hg,ht' t ht,hx''⟩⟩

end

/-!
## The geometric (horizontal) dlog via the first graded piece
-/

open Modular.Geo

namespace Rift

lemma seeded : Seeded p.val (⟨X,X_rim⟩ : rim (p := p) ∅) := by
  intro a
  obtain ⟨b,c,hb,hc,h⟩ := pBasis a.val a.property.1
  refine ⟨fun i => ⟨_,hb i,by simp⟩, ⟨_,hc,by simp⟩,Seeded.lift h⟩

lemma exists_norm (x : Rift p) : ∃ y : Cp p, ‖y‖ = ‖x‖ :=
  let ⟨_, h⟩ := exists_norm_coeff x; ⟨_,h⟩

end Rift

namespace Glint

open Rift Wet

abbrev R (p : Nat.Primes) := rim (∅ : Set (Gp p))
abbrev H (p : Nat.Primes) : Set (Zephyr p) := Billow p

def j : R p →+* base (H p) :=
  ((algebraMap (Rift p) (Sea p)).comp (R p).subtype).codRestrict _ fun x =>
    ⟨(Sea.norm_rift ..).trans_le x.property.1,fun t => billow_smul_rift t _⟩

def T (x : R p) : R p :=
  ⟨theta x.val,(norm_theta_le ..).trans x.property.1,by simp⟩

lemma billow_cp (g : H p) (x : Cp p) :
    g.val • algebraMap _ (Sea p) x = algebraMap _ _ x := by
  rw [Zephyr.smul_cp, billow_res g,one_smul]

variable (Φ : Sea p ≃+* ℂ) (n : ℕ)

lemma clear (g : H p) : g.val • thorn Φ = thorn Φ := by
  obtain ⟨x,hx⟩ := thorn_cp Φ
  rw [← hx,billow_cp]

lemma chain (x : R p) :
    D Φ n (clear Φ) (j x) = j (T x) • k Φ n (Sea.S p) := by
  refine seeded.chain _ j (n := n) (killed _ dvd_rfl)
    (fun y => j (T y) • k Φ n (Sea.S p)) ?_ ?_ ?_ x
  · intro a b
    rw [show T (a+b) = T a + T b from Subtype.ext (map_add theta _ _), map_add, add_smul]
  · intro a b
    rw [show T (a*b) = a*T b + b*T a from Subtype.ext (theta.leibniz ..),
      map_add,map_mul,map_mul,add_smul,mul_smul,mul_smul]
  · rw [show T (p := p) ⟨X,X_rim⟩ = ⟨X,X_rim⟩ from Subtype.ext theta_X, D_apply]
    rfl

lemma scale {x y : Sea p} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxf : ∀ g : H p, g.val • x = x) (hyf : ∀ g : H p, g.val • y = y)
    (c : Cp p) (hc : algebraMap _ _ c = x/y) :
    k Φ n x = (k Φ n y : M (H p) n) := by
  let z := bud n x / bud n y
  have hz : z ^ (p.val ^ n) = algebraMap _ _ c := by rw [hc, div_pow,bud_pow,bud_pow]

  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos (p.val ^ n))
  let v : Sea p := algebraMap _ _ u
  have eq : v ^ (p.val ^ n) = x/y := by rw [← map_pow,hu,hc]
  have ne : v ≠ 0 := by
    intro h
    exact div_ne_zero hx hy (by rw [← eq,h,zero_pow (NeZero.ne _)])
  have hz' : (z/v) ^ (p.val ^ n) = 1 := by
    rw [div_pow,hz,hc,eq,div_self (div_ne_zero hx hy)]
  obtain ⟨i,hi⟩ := exists_tooth Φ hz'
  rw [k,k]; congr 1
  funext g
  have e : g.val • z = z := by
    have hf : g.val • v = v := billow_cp ..
    rw [(div_eq_iff ne).mp hi.symm,smul_mul',hf,smul_tooth,billow_chi g,one_mul]
  unfold z at e
  have sd (a b : Sea p) : g.val • (a/b) = g.val • a / g.val • b :=
    map_div₀ (MulSemiringAction.toRingHom _ _ g.val) _ _
  rw [sd,tag_root Φ n hx (hxf g),tag_root Φ n hy (hyf g),
    mul_div_mul_comm] at e
  have he := (mul_eq_right₀ (div_ne_zero (bud_ne n hx) (bud_ne n hy))).mp e
  rw [kappa,kappa, (tooth_injective Φ) ((div_eq_one_iff_eq (tooth_ne Φ _)).mp he)]

lemma descend {v : Rift p} (hv : v ≠ 0) (d : R p) (hd : theta v = v*d.val) :
    k Φ n (algebraMap _ (Sea p) v) = j d • k (J := H p) Φ n (Sea.S p) := by
  obtain ⟨y,hy⟩ := exists_norm v
  have hn : ‖y⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, hy, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x : R p := ⟨_,hn.le,by simp⟩
  have dx : T x = x*d := Subtype.ext <| show theta (y⁻¹ • v) = (y⁻¹ • v) * d.val by
    rw [theta.map_smul,hd,smul_mul_assoc]
  have nx : ‖(j x).val‖ = 1 := (Sea.norm_rift _).trans hn
  have nv : algebraMap _ (Sea p) v ≠ 0 := (map_ne_zero_iff _ Sea.injective_rift).mpr hv
  have hc : algebraMap _ (Sea p) y⁻¹ = (j x).val / algebraMap _ (Sea p) v := by
    apply (eq_div_iff nv).mpr
    rw [IsScalarTower.algebraMap_apply (Cp p) (Rift p) (Sea p), ← map_mul,← Algebra.smul_def]
    rfl
  rw [← scale Φ n (norm_ne_zero_iff.mp (nx ▸ one_ne_zero)) nv
    (j x).property.2 (fun _ => billow_smul_rift ..) _ hc]
  apply (unit nx).smul_left_cancel.mp
  rw [← D_apply Φ n (clear Φ),chain,dx,map_mul,mul_smul]

lemma hor_kappa (Φ : Sea p ≃+* ℂ) (n : ℕ) (v : (Rift p)ˣ) :
    ∃ e : Zinc p n, ∀ t : Billow p,
      snip n (thorn Φ) *
        (kappa Φ n (algebraMap _ (Sea p) v.val) t -
         snip n (algebraMap _ (Sea p) (algebraMap (Disk p) (Rift p) (Rift.dlog v))) *
           kappa Φ n (Sea.S p) t) =
        t • e - e := by
  let d : R p := ⟨_,(norm_disk _).trans_le (norm_dlog_le v),by simp⟩
  obtain ⟨e,he⟩ := k_read Φ n (descend Φ n v.ne_zero d ((theta_unit v).trans (mul_comm _ _)))
  refine ⟨e,fun t => ?_⟩
  have h := he t
  rw [billow_Zinc_chi t,one_mul] at h
  exact h

end Glint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
