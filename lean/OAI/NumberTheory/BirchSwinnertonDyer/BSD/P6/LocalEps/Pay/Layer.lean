module
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Lengths for local divisors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Pay
open Module


variable {R : Type*} [CommRing R]
    {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Uniformly annihilated. -/
def Quiet (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Prop :=
  ∃ r : R, r ≠ 0 ∧ ∀ x : M, r • x = 0

lemma Quiet.of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) : Quiet R N → Quiet R M
  | ⟨r,h,k⟩ => ⟨r,h,fun x => hf (by rw [map_smul, map_zero, k])⟩

lemma Quiet.of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) : Quiet R M → Quiet R N
  | ⟨r,h,k⟩ => ⟨r,h,fun x => by obtain ⟨y,rfl⟩ := hf x; rw [← map_smul, k, map_zero]⟩

lemma Quiet.of_exact [IsDomain R] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (e : Function.Exact f g) :
    Quiet R M → Quiet R P → Quiet R N := by
  rintro ⟨a,ha,h⟩ ⟨b,hb,k⟩
  refine ⟨a*b, mul_ne_zero ha hb, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (e (b • x)).mp (by rw [map_smul, k])
  rw [mul_smul, ← hy, ← map_smul, h, map_zero]

def layer (p : R) (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M :=
  Submodule.torsion' R M (Submonoid.powers p)

lemma mem_layer {p : R} {x : M} :
    x ∈ layer p M ↔ ∃ n : ℕ, p^n • x = 0 :=
  ⟨by rintro ⟨⟨_,n,rfl⟩,h⟩; exact ⟨n,h⟩,
   by rintro ⟨n,h⟩; exact ⟨⟨_,n,rfl⟩,h⟩⟩

/-- Length of the primary part. -/
def width (p : R) (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  length R (layer p M)

def cut (p : R) (f : M →ₗ[R] N) : layer p M →ₗ[R] layer p N :=
  f.restrict fun _ hx => by
    obtain ⟨n,h⟩ := mem_layer.mp hx
    exact mem_layer.mpr ⟨n, by rw [← map_smul, h, map_zero]⟩

lemma cut_injective {f : M →ₗ[R] N} (hf : Function.Injective f) (p : R) :
    Function.Injective (cut p f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma width_congr (p : R) (e : M ≃ₗ[R] N) : width p M = width p N :=
  le_antisymm
    (length_le_of_injective _ (cut_injective (f := e.toLinearMap) e.injective p))
    (length_le_of_injective _ (cut_injective (f := e.symm.toLinearMap) e.symm.injective p))

lemma width_eq_length {p : R} (h : ∃ n : ℕ, ∀ x : M, p^n • x = 0) :
    width p M = length R M := by
  obtain ⟨n,hn⟩ := h
  have : layer p M = ⊤ := top_unique fun x _ => mem_layer.mpr ⟨n,hn _⟩
  rw [width, this, Module.length_top]

lemma width_subsingleton (p : R) [Subsingleton M] : width p M = 0 :=
  length_eq_zero

lemma width_zero {p r : R} (hc : IsCoprime p r) (hr : ∀ x : M, r • x = 0) :
    width p M = 0 := by
  have : layer p M = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    obtain ⟨n,hn⟩ := mem_layer.mp hx
    obtain ⟨a,b,h⟩ := hc.pow_left (m := n)
    rw [← one_smul R x, ← h, add_smul, mul_smul, mul_smul, hr, hn, smul_zero, smul_zero, add_zero]
  rw [width, this, Module.length_bot]

lemma width_pi {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] (p : R) :
    width p (∀ i, X i) = ∑ i, width p (X i) := by
  let f : layer p (∀ i, X i) →ₗ[R] (∀ i, layer p (X i)) :=
    LinearMap.pi fun i => cut p (LinearMap.proj i)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)), ?_⟩
    classical
    intro y
    choose n hn using fun i => mem_layer.mp (y i).property
    refine ⟨⟨fun i => (y i).val, mem_layer.mpr ⟨Finset.univ.sup n, ?_⟩⟩, rfl⟩
    funext i
    rw [Pi.smul_apply, Pi.zero_apply]
    have : n i ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel this, pow_add, mul_smul, hn, smul_zero]
  exact (LinearEquiv.ofBijective f hf).length_eq.trans (Module.length_pi_of_fintype ..)

section
variable [IsDomain R] [IsPrincipalIdealRing R] {p : R}

lemma Quiet.split (hp : Prime p) (h : Quiet R M) :
    ∃ (n : ℕ) (c : R), IsCoprime p c ∧ ∀ x : M, (p^n * c) • x = 0 := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨c,he,hc⟩ := (FiniteMultiplicity.of_prime_left hp hr).exists_eq_pow_mul_and_not_dvd
  exact ⟨multiplicity p r, c, hp.irreducible.coprime_iff_not_dvd.mpr hc, by simpa only [← he]⟩

lemma cut_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) (hp : Prime p) (h : Quiet R M) :
    Function.Surjective (cut p f) := by
  obtain ⟨n,c,hc,h⟩ := h.split hp
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hf y
  obtain ⟨m,hm⟩ := mem_layer.mp hy
  obtain ⟨a,b,e⟩ := hc.pow_left (m := m)
  refine ⟨⟨(b*c) • x, mem_layer.mpr ⟨n, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [mul_smul, smul_comm _ b, ← mul_smul (p^n), h, smul_zero]
  · change f ((b*c) • x) = y
    rw [map_smul, hx]
    conv_rhs => rw [← one_smul R y, ← e, add_smul, mul_smul, hm, smul_zero, zero_add]

lemma width_exact (hp : Prime p) {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (e : Function.Exact f g) (h : Quiet R N) :
    width p N = width p M + width p P := by
  apply length_eq_add_of_exact _ _ (cut_injective hf p) (cut_surjective hg hp h)
  rintro ⟨y,hy⟩
  rw [Subtype.ext_iff]
  change g y = 0 ↔ _
  rw [e y]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := mem_layer.mp hy
    exact ⟨⟨x, mem_layer.mpr ⟨n, hf (by rw [map_smul, map_zero, hn])⟩⟩, rfl⟩
  · rintro ⟨⟨x,hx⟩,he⟩
    exact ⟨x, congrArg Subtype.val he⟩

/-- Width equals length after specialization to a sufficiently thick point. -/
lemma exists_width_depth (hp : Prime p) (h : Quiet R M) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ {S Y : Type*} [CommRing S] [AddCommGroup Y] [Module S Y]
      (σ : R →+* S), Function.Surjective σ → σ (p ^ n) = 0 →
      ∀ f : M →ₛₗ[σ] Y, Function.Surjective f →
        (∀ x, f x = 0 → ∃ y, p ^ n • y = x) →
        width p M = length S Y := by
  obtain ⟨m, c, hc, hkill⟩ := h.split hp
  use m
  intro n hn S Y _ _ _ σ hσ hs f hf hq
  let := σ.toAlgebra
  let := Module.compHom Y σ
  let : IsScalarTower R S Y :=
    ⟨fun r s y => mul_smul (σ r) s y⟩
  rw [← length_eq_of_surjective (S := R) hσ]
  let g : M →ₗ[R] Y := { f with map_smul' := f.map_smulₛₗ }
  have hex : Function.Exact g.ker.subtype g := fun x =>
    ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
  rw [width_exact hp g.ker.subtype_injective hf hex h,
    width_zero hc, zero_add, width_eq_length]
  · exact ⟨n, fun x => show σ (p ^ n) • x = 0 by rw [hs, zero_smul]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hq x hx
    refine Subtype.ext (show c • (p ^ n • y) = 0 from ?_)
    rw [smul_comm c, ← Nat.sub_add_cancel hn, pow_add, mul_smul, ← mul_smul (p^m), hkill, smul_zero]

end

/-- Integer-valued divisor group here is simply functions on primes.
Our arguments don't require explicit finite support or quotient by associates. -/
abbrev Ledger (R : Type*) [CommRing R] := {p : R // Prime p} → ℤ

/-- Principal divisor; used on nonzero elements. -/
def bill (x : R) : Ledger R := fun p => (emultiplicity p.val x).toNat

/-- Divisor of finite-length module. -/
def cost (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : Ledger R :=
  fun p => (width p.val M).toNat

lemma cost_congr (e : M ≃ₗ[R] N) : cost R M = cost R N := by
  funext p
  simp only [cost, width_congr _ e]

structure Short (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Prop where
  quiet : Quiet R M
  width_ne_top {p : R} : Prime p → width p M ≠ ⊤

lemma cost_pi {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (h : ∀ i, Short R (X i)) :
    cost R (∀ i, X i) = ∑ i, cost R (X i) := by
  funext p
  rw [Finset.sum_apply]
  unfold cost
  have e : (∑ i, width p.val (X i)) = ↑(∑ i, (width p.val (X i)).toNat) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ =>
      (_root_.ENat.natCast_toNat ((h i).width_ne_top p.property)).symm
  rw [width_pi, e, _root_.ENat.toNat_natCast, Nat.cast_sum]

lemma Short.congr (h : Short R M) (e : M ≃ₗ[R] N) : Short R N where
  quiet := Quiet.of_surjective e.toLinearMap e.surjective h.quiet
  width_ne_top hp := by rw [← width_congr _ e]; exact h.width_ne_top hp

/-- Exhibit divisor as principal, with shortness. -/
structure Pays (x : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop where
  ne : x ≠ 0
  short : Short R M
  cost_eq : cost R M = bill x

lemma Pays.congr {x : R} (h : Pays x M) (e : M ≃ₗ[R] N) : Pays x N :=
  ⟨h.ne, h.short.congr e, (cost_congr e.symm).trans h.cost_eq⟩

lemma bill_associated {x y : R} (h : Associated x y) : bill x = bill y := by
  funext p
  have : emultiplicity p.val x = emultiplicity p.val y :=
    le_antisymm (emultiplicity_le_emultiplicity_of_dvd_right h.dvd)
      (emultiplicity_le_emultiplicity_of_dvd_right h.symm.dvd)
  simp [bill, this]

@[simp] lemma bill_one : bill (1:R) = 0 := by
  funext p
  have : emultiplicity p.val 1 = 0 :=
    emultiplicity_eq_zero.mpr fun h => p.property.not_isUnit (isUnit_of_dvd_one h)
  simp [bill, this]

variable [IsDomain R] [IsPrincipalIdealRing R] {p x y : R}

lemma efinite (hp : Prime p) (hx : x ≠ 0) : emultiplicity p x ≠ ⊤ :=
  finiteMultiplicity_iff_emultiplicity_ne_top.mp (FiniteMultiplicity.of_prime_left hp hx)

lemma bill_mul (hx : x ≠ 0) (hy : y ≠ 0) : bill (x*y) = bill x + bill y := by
  funext q
  rw [Pi.add_apply]
  unfold bill
  rw [emultiplicity_mul q.property, ENat.toNat_add (efinite q.property hx) (efinite q.property hy), Nat.cast_add]

lemma bill_prod {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, f i ≠ 0) :
    bill (∏ i ∈ s, f i) = ∑ i ∈ s, bill (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi, bill_mul h.1 (Finset.prod_ne_zero_iff.mpr h.2),
      ih h.2]

open UniqueFactorizationMonoid in
lemma associated_of_emultiplicities (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p, Prime p → emultiplicity p x = emultiplicity p y) : Associated x y :=
  associated_of_dvd_dvd
    ((dvd_iff_emultiplicity_le hx).mpr fun p hp => (h p hp).le)
    ((dvd_iff_emultiplicity_le hy).mpr fun p hp => (h p hp).ge)

private lemma from_top {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : (a.toNat : ℤ) = b.toNat) : a = b := by
  rw [← _root_.ENat.natCast_toNat ha, ← _root_.ENat.natCast_toNat hb, Nat.cast_inj.mp h]

lemma associated_of_bill (hx : x ≠ 0) (hy : y ≠ 0) (h : bill x = bill y) :
    Associated x y :=
  associated_of_emultiplicities hx hy fun p hp =>
    from_top (efinite hp hx) (efinite hp hy) (congrFun h ⟨p,hp⟩)

lemma Pays.width_eq (h : Pays x M) (hp : Prime p) : width p M = emultiplicity p x :=
  from_top (h.short.width_ne_top hp) (efinite hp h.ne) (congrFun h.cost_eq ⟨p,hp⟩)

lemma Pays.of_width (hx : x ≠ 0) (hq : Quiet R M)
    (h : ∀ p, Prime p → width p M = emultiplicity p x) : Pays x M where
  ne := hx
  short := ⟨hq, fun hp => by rw [h _ hp]; exact efinite hp hx⟩
  cost_eq := by
    funext p
    simp only [cost, bill, h _ p.property]

lemma cost_exact (h : Short R N) {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (e : Function.Exact f g) :
    cost R N = cost R M + cost R P := by
  funext p
  rw [Pi.add_apply]
  unfold cost
  have := h.width_ne_top p.property
  rw [width_exact p.property hf hg e h.quiet] at this ⊢
  rw [ENat.toNat_add, Nat.cast_add] <;> simp_all

lemma Short.of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (e : Function.Exact f g)
    (h : Short R M) (k : Short R P) : Short R N := by
  have hq := Quiet.of_exact e h.quiet k.quiet
  exact ⟨hq, fun hp => by rw [width_exact hp hf hg e hq]; simp [h.width_ne_top hp, k.width_ne_top hp]⟩

lemma Pays.of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (e : Function.Exact f g)
    (h : Pays x M) (k : Pays y P) : Pays (x*y) N := by
  have hs := Short.of_exact hf hg e h.short k.short
  exact ⟨mul_ne_zero h.ne k.ne, hs, by rw [bill_mul h.ne k.ne, cost_exact hs hf hg e,
    h.cost_eq, k.cost_eq]⟩

omit [IsPrincipalIdealRing R] in
lemma short_pi {ι : Type*} [Fintype ι]
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (h : ∀ i, Short R (X i)) : Short R (∀ i, X i) where
  quiet := by
    choose c hc he using fun i => (h i).quiet
    exact ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), fun x => funext fun i => by
      obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
      rw [hr, mul_comm, Pi.smul_apply, mul_smul, he, smul_zero, Pi.zero_apply]⟩
  width_ne_top {p} hp := by
    have e : (∑ i, width p (X i)) = ↑(∑ i, (width p (X i)).toNat) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ =>
        (_root_.ENat.natCast_toNat ((h i).width_ne_top hp)).symm
    rw [width_pi, e]; exact _root_.ENat.natCast_ne_top _

lemma pays_pi {ι : Type*} [Fintype ι] {f : ι → R}
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (h : ∀ i, Pays (f i) (X i)) : Pays (∏ i, f i) (∀ i, X i) where
  ne := Finset.prod_ne_zero_iff.mpr (fun i _ => (h i).ne)
  short := short_pi X (fun i => (h i).short)
  cost_eq := by
    rw [cost_pi X (fun i => (h i).short), bill_prod (fun i _ => (h i).ne)]
    exact Finset.sum_congr rfl fun i _ => (h i).cost_eq

end Pay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
