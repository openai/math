module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.PGroup
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy
import Mathlib.GroupTheory.Sylow

/-! # Permutation-packet dévissage -/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
## Local systems from subgroup actions

Here we use an abstract group receiving monodromy through a homomorphism
with open kernel. The local system of a coinduced coefficient is expressed
in trivialization over a left transversal.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Site Filter Topology

variable {S : Site} {X : Spc} {p : S.Pt X}
variable {G : Type 1} [Group G]

/-- An open-kernel quotient. -/
structure Porthole (p : S.Pt X) (G : Type 1) [Group G] where
  proj : Loop p →* G
  trivial : ∀ᶠ a in 𝓝 1, proj a = 1
  surj : Function.Surjective proj

namespace Porthole

variable (w : Porthole p G) {H : Subgroup G}

/-- The transitive carousel of left cosets. -/
def cosets (w : Porthole p G) (H : Subgroup G) : Carousel p (G ⧸ H) where
  act := (MulAction.toPermHom G _).comp w.proj
  trivial := by
    filter_upwards [w.trivial] with a e
    rw [MonoidHom.comp_apply,e,map_one]

theorem transitive (H) : (w.cosets H).Transitive := by
  refine ⟨inferInstance,fun i j => ?_⟩
  obtain ⟨g,h⟩ := MulAction.exists_smul_eq G i j
  obtain ⟨a,rfl⟩ := w.surj g
  exact ⟨a,h⟩

/-- If i is target, the element acting in the H-fiber. -/
def factor (g : G) (i : G ⧸ H) : H :=
  ⟨i.out⁻¹ * (g * (g⁻¹ • i).out), by
    refine QuotientGroup.eq.mp ?_
    exact i.out_eq.trans ((smul_inv_smul g i).symm.trans
      (congrArg (fun j : G ⧸ H => g • j) (g⁻¹ • i).out_eq.symm))⟩

theorem factor_one (i : G ⧸ H) : factor 1 i = 1 := by
  apply Subtype.ext
  simp [factor]

theorem factor_mul (g h : G) (i : G ⧸ H) :
    factor (g*h) i = factor g i * factor h (g⁻¹ • i) := by
  apply Subtype.ext
  simp [factor,mul_smul,mul_assoc]

theorem factor_eq (g : G) (i : G ⧸ H) :
    i.out * (factor g i : G) = g * (g⁻¹ • i).out :=
  mul_inv_cancel_left _ _

variable {M N : Type 1} [AddCommGroup M] [AddCommGroup N]
variable (ρ : H →* AddMonoid.End M) (σ : H →* AddMonoid.End N)

def coinduce : G →* AddMonoid.End (G ⧸ H → M) where
  toFun g := {
    toFun := fun f i => ρ (factor g i) (f (g⁻¹ • i))
    map_zero' := funext fun i => map_zero (ρ (factor g i))
    map_add' := fun _ _ => funext fun i => map_add (ρ (factor g i)) _ _ }
  map_one' := by
    ext f i
    change ρ (factor 1 i) (f _) = f i
    rw [inv_one, one_smul, factor_one, map_one]
    rfl
  map_mul' g h := by
    ext f i
    change ρ (factor (g*h) i) (f _) = _
    rw [mul_inv_rev, mul_smul, factor_mul, map_mul]
    rfl

def induced (w : Porthole p G) (ρ : H →* AddMonoid.End M) :
    Monodromy p (G ⧸ H → M) where
  act := (coinduce ρ).comp w.proj
  trivial := by
    filter_upwards [w.trivial] with a e
    rw [MonoidHom.comp_apply,e,map_one]

theorem induced_one :
    w.induced (1 : H →* AddMonoid.End M) = (w.cosets H).functions M := rfl

variable (h : S.PathBase X)

@[instance_reducible]
def localSystem (w : Porthole p G) (h : S.PathBase X) (ρ : H →* AddMonoid.End M) :=
  (w.induced ρ).inflate h

def localMap [Finite G] [Finite M] [Finite N] (f : M →+ N)
    (hf : ∀ a m, σ a (f m) = f (ρ a m)) :
    (w.localSystem h ρ).Hom (w.localSystem h σ) :=
  Monodromy.map _ _ _
    ⟨⟨fun x i => f (x i), funext fun _ => map_zero _⟩, fun _ _ => funext fun _ => map_add f _ _⟩
    (fun _ _ => funext fun _ => hf _ _)

variable (R : G →* AddMonoid.End M)

def restrict (R : G →* AddMonoid.End M) (H : Subgroup G) :=
  R.comp H.subtype

theorem apply_apply (g a : G) (m : M) : R g (R a m) = R (g*a) m := by
  rw [map_mul]
  rfl

def diagonal (R : G →* AddMonoid.End M) (H : Subgroup G) : M →+ (G ⧸ H → M) where
  toFun m i := R i.out⁻¹ m
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem diagonal_comm (H) (g : G) (m) :
    coinduce (restrict R H) g (diagonal R H m) = diagonal R H (R g m) := by
  funext i
  change R (i.out⁻¹ * (g * (g⁻¹ • i).out)) (R (g⁻¹ • i).out⁻¹ m) = R i.out⁻¹ (R g m)
  rw [apply_apply,apply_apply]
  simp [mul_assoc]

variable [Fintype (G ⧸ H)]

def fold (R : G →* AddMonoid.End M) : (G ⧸ H → M) →+ M where
  toFun x := ∑ i, R i.out (x i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem fold_comm (g : G) (x : G ⧸ H → M) :
    R g (fold R x) = fold R (coinduce (restrict R H) g x) := by
  change R g (∑ i, R i.out (x i)) = ∑ i, R i.out (R (factor g i) (x (g⁻¹ • i)))
  rw [map_sum]
  symm
  refine Fintype.sum_equiv ((MulAction.toPermHom G (G ⧸ H)) g⁻¹) _ _ (fun i => ?_)
  rw [apply_apply,factor_eq,← apply_apply]
  rfl

theorem fold_diagonal (m) :
    fold R (diagonal R H m) = Nat.card (G ⧸ H) • m := by
  change (∑ i : G ⧸ H, R i.out (R i.out⁻¹ m)) = _
  have u : R 1 m = m := by rw [map_one]; rfl
  simp only [apply_apply,mul_inv_cancel,u,Finset.sum_const,Finset.card_univ,
    Nat.card_eq_fintype_card]

end Porthole
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Peeling ℓ-primary actions
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Peel

open Function

variable {H : Type 1} [Group H] {M : Type 1} [AddCommGroup M]
variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Mod (ℓ : ℕ) := ULift.{1} (ZMod ℓ)

variable (ρ : H →* AddMonoid.End M)

private theorem fixed [Finite M] [Nontrivial M] (h : IsPGroup ℓ H)
    {n : ℕ} (k : ∀ x : M, (ℓ ^ n) • x = 0) :
    ∃ x : M, x ≠ 0 ∧ ℓ • x = 0 ∧ ∀ a, ρ a x = x := by
  let : MulAction H M :=
    { smul := fun a x => ρ a x
      one_smul := fun x => by change ρ 1 x = _; rw [map_one]; rfl
      mul_smul := fun a b x => by change ρ (a*b) x = _; rw [map_mul]; rfl }
  have pg : IsPGroup ℓ (Multiplicative M) := fun x => ⟨n,k x⟩
  have d : ℓ ∣ Nat.card M := pg.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨x,hx,e⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point M d
    (a := 0) (fun a => map_zero (ρ a))
  have hk := k x
  clear k
  induction n with
  | zero => exact (e (by simpa using hk.symm)).elim
  | succ n ih =>
    by_cases z : (ℓ ^ n) • x = 0
    · exact ih z
    exact ⟨_,z,by rw [← mul_smul, ← pow_succ']; exact hk,
      fun a => by rw [map_nsmul,show ρ a x = x from hx a]⟩

theorem injection [Finite M] [Nontrivial M] (h : IsPGroup ℓ H)
    {n : ℕ} (k : ∀ x : M, (ℓ ^ n) • x = 0) :
    ∃ f : Mod ℓ →+ M, Injective f ∧ ∀ a y, ρ a (f y) = f y := by
  obtain ⟨x,hx,e,t⟩ := fixed ρ h k
  let f : ℤ →+ M := AddMonoidHom.mk' (fun z => z • x) (fun _ _ => add_smul ..)
  have hf : f ℓ = 0 := by
    change (ℓ : ℤ) • x = 0
    simpa using e
  let g := ZMod.lift ℓ ⟨f,hf⟩
  have hg : Injective g := by
    refine (ZMod.lift_injective _).mpr (fun z hz => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_)
    rw [← addOrderOf_eq_prime e hx]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  let down : Mod ℓ →+ ZMod ℓ := AddMonoidHom.mk' ULift.down (fun _ _ => rfl)
  refine ⟨g.comp down,hg.comp ULift.down_injective,?_⟩
  rintro a ⟨y⟩
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
  change ρ a (g z) = g z
  rw [show g z = z • x from ZMod.lift_coe ..,map_zsmul,t]

open QuotientAddGroup

theorem step [Finite M] [Nontrivial M] (h : IsPGroup ℓ H)
    {n : ℕ} (k : ∀ x : M, (ℓ ^ n) • x = 0) :
    ∃ (f : Mod ℓ →+ M) (Q : Type 1) (_ : Finite Q) (_inst : AddCommGroup Q)
      (σ : H →* AddMonoid.End Q) (g : M →+ Q),
      Nat.card Q < Nat.card M ∧ ShortExact f g ∧
      (∀ a y, ρ a (f y) = f y) ∧ ∀ a x, σ a (g x) = g (ρ a x) := by
  obtain ⟨f,hf,c⟩ := injection ρ h k
  let Q := M ⧸ f.range
  let g := mk' f.range
  have hg : Surjective g := mk'_surjective _
  have t (a) : f.range ≤ f.range.comap (ρ a) := by rintro _ ⟨x,rfl⟩; exact ⟨_,(c a x).symm⟩
  let σ : H →* AddMonoid.End Q :=
    { toFun := fun a => map _ _ _ (t a)
      map_one' := by
        ext y; obtain ⟨x,rfl⟩ := hg y
        change g (ρ 1 x) = g x
        rw [map_one]; rfl
      map_mul' := fun a b => by
        ext y; obtain ⟨x,rfl⟩ := hg y
        change g (ρ (a*b) x) = g (ρ a (ρ b x))
        rw [map_mul]; rfl }
  have exactSeq : Function.Exact f g := fun x => eq_zero_iff x
  refine ⟨_,Q,inferInstance,inferInstance,σ,g,?_,
    { inj := hf, surj := hg, exact := exactSeq }, c, fun _ _ => rfl⟩
  by_contra! e
  obtain ⟨y,hy⟩ := exists_ne (0 : Mod ℓ)
  apply hf.ne hy
  apply (hg.bijective_of_nat_card_le e).1
  rw [(exactSeq _).mpr ⟨y,rfl⟩, map_zero,map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Peel

/-!
## Sylow dévissage

To check an extension- and retract-stable property for finite locally
constant sheaves killed by a fixed power of ℓ, it suffices to check
transitive permutation packets with prime-to-ℓ cardinality, coefficients
ℤ/ℓℤ (and the zero case).

Indeed pass to the Sylow subgroup, where the action admits an invariant
cyclic subgroup of order ℓ. Thus the coinduced restriction, admitting
a trace splitting, can be peeled down to a single such packet.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Site Sh Porthole Function

variable {S : Site} {X : Spc}

namespace Devise

structure Allowed (ℓ n : ℕ) (F : Sh S X) : Prop where
  lisse : F.FinLisse
  killed (p) (x : F.pt p) : (ℓ^(n+1)) • x = 0

end Devise

open Devise

/-- Rules for Sylow dévissage. -/
structure Devise (ℓ n : ℕ) (p : S.Pt X) (h : S.PathBase X) (P : Sh S X → Prop) : Prop where
  zero {F : Sh S X} : (∀ q, Subsingleton (F.pt q)) → P F
  extension {F G H} : Allowed ℓ n F → Allowed ℓ n G → Allowed ℓ n H →
    ∀ (f : F.Hom G) (g : G.Hom H), SES f g → P F → P H → P G
  retract {F G} : Allowed ℓ n F → Allowed ℓ n G →
    ∀ (f : F.Hom G) (g : G.Hom F), g.comp f = F.id → P G → P F
  test {I : Type 1} [Finite I] (C : Carousel p I) : C.Transitive → ¬ ℓ ∣ Nat.card I →
    P (C.packet h (Peel.Mod ℓ))

/-- Dévissage rules (at one fixed level). -/
structure FavoriteAt (ℓ n : ℕ) (P : Sh S X → Prop) : Prop where
  zero {F : Sh S X} : (∀ q, Subsingleton (F.pt q)) → P F
  extension {F G H} : Allowed ℓ n F → Allowed ℓ n G → Allowed ℓ n H →
    ∀ (f : F.Hom G) (g : G.Hom H), SES f g → P F → P H → P G
  retract {F G} : Allowed ℓ n F → Allowed ℓ n G →
    ∀ (f : F.Hom G) (g : G.Hom F), g.comp f = F.id → P G → P F

namespace Devise

theorem annihilate (ℓ n : ℕ) (x : Peel.Mod ℓ) : (ℓ^(n+1)) • x = 0 := by
  apply ULift.down_injective
  change (ℓ^(n+1)) • x.down = 0
  rw [pow_succ, mul_smul, nsmul_eq_mul ℓ, ZMod.natCast_self, zero_mul, smul_zero]

variable {ℓ n : ℕ} [Fact ℓ.Prime] {p : S.Pt X} {h : S.PathBase X} {P : Sh S X → Prop}
variable (d : FavoriteAt ℓ n P)
variable {G : Type 1} [Group G] [Finite G]

omit [Fact ℓ.Prime] in
private theorem allow {H : Subgroup G} (w : Porthole p G) {M : Type 1} [AddCommGroup M]
    [Finite M] (ρ : H →* AddMonoid.End M) (k : ∀ x : M, (ℓ^(n+1)) • x = 0) :
    Allowed ℓ n (w.localSystem h ρ) where
  lisse := (w.induced ρ).lisse h
  killed _ x := funext fun i => k (x i)

include d in
private theorem peel {H : Subgroup G} (w : Porthole p G)
    (hh : IsPGroup ℓ H) (test : P ((w.cosets H).packet h (Peel.Mod ℓ)))
    {M : Type 1} [AddCommGroup M] [Finite M] (ρ : H →* AddMonoid.End M)
    (k : ∀ x : M, (ℓ^(n+1)) • x = 0) :
    P (w.localSystem h ρ) := by
  induction e : Nat.card M using Nat.strong_induction_on generalizing M with
  | _ _ ih =>
    subst_vars
    cases subsingleton_or_nontrivial M
    · exact d.zero (fun _ => inferInstanceAs (Subsingleton (G ⧸ H → M)))
    obtain ⟨f,Q,_,_,σ,g,lt,ses,a,b⟩ := Peel.step ρ hh k
    have t (y : Q) : (ℓ^(n+1)) • y = 0 := by
      obtain ⟨x,rfl⟩ := ses.surj y
      rw [← map_nsmul,k,map_zero]
    refine d.extension (allow w 1 (annihilate _ _)) (allow w ρ k) (allow w σ t)
      (w.localMap 1 ρ h f a) (w.localMap ρ σ h g b)
      (fun _ => ?_) test (ih _ lt σ t rfl)
    exact ShortExact.piMap (A := fun _ : G ⧸ H => Ab.of (Peel.Mod ℓ))
      (B := fun _ => Ab.of M) (C := fun _ => Ab.of Q)
      (f := fun _ => f) (g := fun _ => g) (fun _ => ses)

theorem bezout {M : Type*} [AddCommGroup M] {k t : ℕ} (c : k.Coprime t)
    {x : M} (e : k • x = 0) : (k.gcdB t) • t • x = x := by
  have a := congrArg (fun z : ℤ => z • x) (Nat.gcd_eq_gcd_ab k t)
  rw [c, mul_comm _ (k.gcdA t), mul_comm _ (k.gcdB t)] at a
  simpa [add_smul,mul_smul,e] using a.symm

include d in
theorem of_action {F : Sh S X} (f : Allowed ℓ n F)
    (w : Porthole p G) (R : G →* AddMonoid.End (F.pt p))
    (r : ∀ (a : Loop p) x, a.map f.lisse x = R (w.proj a) x)
    (H : Subgroup G) (hh : IsPGroup ℓ H) (c : ¬ ℓ ∣ Nat.card (G ⧸ H))
    (test : P ((w.cosets H).packet h (Peel.Mod ℓ))) :
    P F := by
  have := f.lisse.finite p
  let := Fintype.ofFinite (G ⧸ H)
  let ρ := restrict R H
  have g : Allowed ℓ n (w.localSystem h ρ) := allow w ρ (f.killed p)
  have go (a : Loop p) (x) : a.map g.lisse x = coinduce ρ (w.proj a) x :=
    (w.induced ρ).loop h a x
  obtain ⟨u,hu⟩ := h.full f.lisse g.lisse (p := p) (diagonal R H) (fun a x => by
    rw [r,go]
    exact diagonal_comm ..)
  let z := Nat.gcdB (ℓ^(n+1)) (Nat.card (G ⧸ H))
  obtain ⟨v,hv⟩ := h.full g.lisse f.lisse (p := p) (z • fold R) (fun a x => by
    rw [go,r,AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,map_zsmul]
    exact congrArg (z • ·) (fold_comm ..))
  refine d.retract f g u v (h.faithful f.lisse f.lisse p ?_)
    (peel d w hh test ρ (f.killed p))
  ext x
  change v.pt p (u.pt p x) = x
  rw [hu,hv,AddMonoidHom.smul_apply,fold_diagonal]
  have hl : ℓ.Prime := Fact.out
  exact bezout ((hl.coprime_iff_not_dvd.mpr c).pow_left _) (f.killed p x)

/-- Sylow dévissage. -/
theorem all (d : Devise ℓ n p h P) {F : Sh S X} (f : Allowed ℓ n F) : P F := by
  have := f.lisse.finite p
  let ρ := (f.lisse.monodromy p).toHomUnits
  have : Finite (AddMonoid.End (F.pt p)) := Finite.of_injective _ DFunLike.coe_injective
  let w : Porthole p ρ.range :=
    { proj := ρ.rangeRestrict
      surj := ρ.rangeRestrict_surjective
      trivial := by
        filter_upwards [(1 : Loop p).locally_map f.lisse] with a e
        apply Subtype.ext
        apply Units.ext
        ext x
        exact DFunLike.congr_fun e x }
  let s : Sylow ℓ ρ.range := default
  exact of_action ⟨d.zero,d.extension,d.retract⟩ f w ((Units.coeHom _).comp ρ.range.subtype)
    (fun _ _ => rfl) s s.isPGroup' s.not_dvd_index
    (d.test _ (w.transitive s) s.not_dvd_index)

end Devise

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
