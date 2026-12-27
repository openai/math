module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.TallyProof
import Mathlib.Algebra.Module.SnakeLemma

/-!
# Unit/class indices seen by a screen
-/

@[expose] public section
noncomputable section

/- Adapted from the [screen obstruction calculation](Patch/Screen/Defect.lean). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch.Screen

open Matrix Function Length
variable {R : Type} [CommRing R] {U : Type} (S : Screen R U)

variable {M : Type} [AddCommGroup M] [Module R M]
  {N : Type} [AddCommGroup N] [Module R N]
  {O : Type} [AddCommGroup O] [Module R O]

open LinearMap (piMap)

/-- Functoriality of observations in the test module. -/
def relay (f : M →ₗ[R] N) : S.space M →ₗ[R] S.space N :=
  (piMap (fun _ => f)).restrict fun _ hx => Accepts.map hx f

theorem relay_apply (f : M →ₗ[R] N) (x : S.space M) :
    (S.relay f x).val = f ∘ x.val := rfl

theorem draw_natural (f : M →ₗ[R] N) (x : S.space M) :
    f ∘ S.draw M x = S.draw N (S.relay f x) := by
  apply S.detect.unique _ (S.draw_zero _)
  · rw [draw_read, ← map_act, draw_read, relay_apply]
  · rw [← map_act, draw_zero]
    exact funext fun _ => map_zero f

theorem exists_boundary {f : M →ₗ[R] N} {g : N →ₗ[R] O}
    (ex : Exact f g) (hf : Injective f) (hg : Surjective g) :
    ∃ d : S.space O →ₗ[R] S.Defect M, Exact (S.relay g) d ∧ Exact d (S.raise f) ∧
      ∀ x y, g ∘ y = S.draw O x → ∀ z, f ∘ z = act S.D y → d x = Cok.mk _ z := by
  let d := SnakeLemma.δ'
    (actL M S.D) (actL N S.D) (actL O S.D)
    (piMap fun _ => f) (piMap fun _ => g) (exact_piMap _ _ (fun _ => ex))
    (piMap fun _ => f) (piMap fun _ => g) (exact_piMap _ _ (fun _ => ex))
    (LinearMap.ext (map_act f S.D)) (LinearMap.ext (map_act g S.D))
    (S.draw O) S.draw_exact
    (Cok.mk _) (fun _ => Cok.zero_iff ..)
    (Surjective.piMap fun _ => hg) (Injective.piMap fun _ => hf)
  refine ⟨d, ?_, ?_, ?_⟩
  · exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ _ S.draw_exact _ _ _ _ _ _ _
      (LinearMap.ext (S.draw_natural g)) S.draw_injective
  · exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Cok.mk _) (fun _ => Cok.zero_iff ..) _ _ _ rfl (Cok.onto _)
  · intro x y hy z hz
    exact SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y hy z hz

end BSD.P6.Patch.Screen

namespace BSD.P6.Prim.Tune
open Patch Function Filter Length
open Nat (Primes)
open Fintype (linearCombination)

variable {p : Primes}
local notation "Z" => ℤ_[p]
local notation "Q" n:arg => ZMod (p.val ^ n)
variable {G L : Type} [Fintype L] (D : Screen ℤ_[p] G)

scoped instance alg (n : ℕ) : Algebra Z (Q n) := (PadicInt.toZModPow n).toAlgebra

def down (n : ℕ) : Z →ₗ[Z] Q n := Algebra.linearMap _ _

def drop {n m : ℕ} (h : n ≤ m) : Q m →ₗ[Z] Q n :=
  AlgHom.toLinearMap
    { ZMod.castHom (pow_dvd_pow p.val h) _ with
      commutes' := PadicInt.cast_toZModPow _ _ h }

abbrev liftable (n : ℕ) : Submodule Z (D.space (Q n)) :=
  LinearMap.range (D.relay (down n))

variable (z : L → D.space ℤ_[p])

abbrev cols (n : ℕ) : Submodule Z (D.space (Q n)) :=
  (LinearMap.range (linearCombination Z z)).map (D.relay (down n))

abbrev Debt := Cok (linearCombination Z z)

/-- At level n the Kummer map lands in some module X; V,U,J are
(class-extension, units, elliptic-unit) parts after projection. -/
structure Chart (n : ℕ) where
  X : Type
  [add : AddCommGroup X]
  [moduleZ : Module Z X]
  V : Submodule Z X
  U : Submodule Z X
  J : Submodule Z X
  s : D.space (Q n) →ₗ[Z] X
  onto : LinearMap.range s = V
  rels : J.comap s = cols D z n
  units : ∀ᶠ m in atTop, ∀ h : n ≤ m,
    LinearMap.range (s.comp (D.relay (drop h))) = U

attribute [instance] Chart.add Chart.moduleZ
variable {D z}
abbrev Chart.Index {n : ℕ} (c : Chart D z n) := c.U ⧸ c.J.submoduleOf c.U
abbrev Chart.Class {n : ℕ} (c : Chart D z n) := c.V ⧸ c.U.submoduleOf c.V

variable {n : ℕ} (c : Chart D z n)

variable (p)
abbrev mulP (A : Type) [AddCommGroup A] [Module Z A] (n : ℕ) : A →ₗ[Z] A :=
  LinearMap.lsmul Z A ((p : Z) ^ n)

variable (D)
abbrev Bad (n : ℕ) := LinearMap.ker (mulP p (D.Defect Z) n)

theorem down_onto : Surjective (down (p := p) n) :=
  ZMod.ringHom_surjective (PadicInt.toZModPow n)

theorem down_exact : Exact (mulP p Z n) (down n) := fun x =>
  show x ∈ RingHom.ker (PadicInt.toZModPow n) ↔ _ from by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm

variable {p}

private theorem bridge (n : ℕ) :
    ∃ d : D.space (Q n) →ₗ[Z] D.Defect Z,
      LinearMap.ker d = liftable D n ∧ LinearMap.range d = Bad (p := p) D n ∧
      ∀ x y, down n ∘ y = D.draw (Q n) x → ∀ b, (p : Z)^n • b = act D.D y → d x = Cok.mk _ b := by
  obtain ⟨d,hk,hr,h⟩ := D.exists_boundary (down_exact (n := n) p)
    (smul_right_injective _ (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)) (down_onto p)
  refine ⟨d, LinearMap.exact_iff.mp hk, ?_, h⟩
  rw [← LinearMap.exact_iff.mp hr]
  apply congrArg LinearMap.ker
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := Cok.onto _ x
  exact (D.raise_mk _ x).trans (map_smul _ ((p : Z)^n) _)

/-- Stable image identifies solutions reduced from integral solutions.
Proof: bounded exponents in Defect by ascending chain condition;
Bockstein obstruction of a reduction is divisible by a high power
of p in this torsion module (compute both obstructions on the
same lift y). -/
theorem stable (n : ℕ) :
    ∀ᶠ m in atTop, ∀ h : n ≤ m, LinearMap.range (D.relay (drop h)) = liftable D n := by
  have mon : Monotone (Bad p D) := by
    refine monotone_nat_of_le_succ fun i x (hx : (p : Z)^i • x = 0) =>
      show (p : Z)^(i+1) • x = 0 by rw [pow_succ',mul_smul,hx,smul_zero]
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, mon⟩
  obtain ⟨d,ker,-,form⟩ := bridge D n
  filter_upwards [eventually_ge_atTop (n+k)] with m hm
  intro h
  have comm : ∀ a : Z, drop h (down m a) = down n a := PadicInt.cast_toZModPow _ _ h
  apply le_antisymm
  swap
  · rintro _ ⟨x,rfl⟩
    exact ⟨D.relay (down m) x, Subtype.ext (funext fun _ => comm _)⟩
  rintro _ ⟨x,rfl⟩
  rw [← ker]
  obtain ⟨y,hy⟩ := Surjective.comp_left (down_onto p) (D.draw (Q m) x)
  change down m ∘ y = _ at hy
  obtain ⟨b,hb⟩ : ∃ b, (p : Z)^m • b = act D.D y :=
    (exact_piMap _ _ (fun _ => down_exact (n := m) p) _).mp <|
      (map_act (down m) D.D y).trans (by rw [hy, D.draw_zero])
  rw [LinearMap.mem_ker,form _ y _ ((p : Z)^(m-n) • b), map_smul]
  · have eq : Bad p D (m-n) = Bad p D m :=
      (hk _ (by omega)).symm.trans (hk _ (by omega))
    change _ ∈ Bad p D (m-n)
    rw [eq]
    change (p : Z)^m • (_ : D.Defect Z) = 0
    rw [← map_smul,hb,Cok.zero_iff]
    exact ⟨y,rfl⟩
  · rw [← mul_smul,← pow_add, Nat.add_sub_of_le h,hb]
  · rw [← D.draw_natural, ← hy]
    exact funext fun _ => (comm _).symm

variable {D}

namespace Chart

private theorem landing : LinearMap.range (c.s.comp (D.relay (down n))) = c.U := by
  obtain ⟨m,⟨a,b⟩,h⟩ := (((stable D n).and c.units).and (eventually_ge_atTop n)).exists
  rw [← b h, LinearMap.range_comp, LinearMap.range_comp, a h]

private theorem preim : c.U.comap c.s = liftable D n := by
  rw [← c.landing,LinearMap.range_comp,Submodule.comap_map_eq]
  refine sup_eq_left.mpr ?_
  calc
    _ ≤ c.J.comap c.s := fun x (h : c.s x = 0) => by
      rw [Submodule.mem_comap,h]; exact c.J.zero_mem
    _ ≤ _ := by rw [c.rels]; rintro _ ⟨x,-,rfl⟩; exact ⟨_,rfl⟩

private theorem quotient {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module Z A] [Module Z B] (f : A →ₗ[Z] B) {V : Submodule Z B} (U : Submodule Z B)
    (hf : LinearMap.range f = V) :
    ∃ g : A →ₗ[Z] V ⧸ U.submoduleOf V, Surjective g ∧ LinearMap.ker g = U.comap f := by
  subst V
  exact ⟨(U.submoduleOf _).mkQ.comp f.rangeRestrict,
    (Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict, by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]; rfl⟩

/-- Class sector by Bockstein. -/
theorem class_iso : Nonempty (c.Class ≃ₗ[Z] Bad p D n) := by
  obtain ⟨g,hg,ker⟩ := quotient c.s c.U c.onto
  obtain ⟨d,ker',im,-⟩ := bridge D n
  have e := (g.quotKerEquivOfSurjective hg).symm
  rw [ker,c.preim,← ker'] at e
  rw [← im]
  exact ⟨e.trans d.quotKerEquivRange⟩

private theorem ker_relay :
    LinearMap.ker (D.relay (down n)) = LinearMap.range (mulP p _ n) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy⟩ : ∃ y, mulP p Z n ∘ y = x.val :=
      (exact_piMap _ _ (fun _ => down_exact p) _).mp (congrArg Subtype.val h)
    have hi : Injective (mulP p Z n) :=
      smul_right_injective _ (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)
    exact ⟨⟨y, (D.accepts_map_iff hi y).mp (hy ▸ x.property)⟩, Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (Subtype.ext (funext fun i =>
      (down_exact p).apply_apply_eq_zero (y.val i)))

theorem index_exact :
    ∃ g : Debt D z →ₗ[Z] c.Index, Surjective g ∧ Exact (mulP p _ n) g := by
  obtain ⟨g,hg,ker⟩ := quotient _ c.J c.landing
  rw [Submodule.comap_comp,c.rels,cols,Submodule.comap_map_eq,ker_relay] at ker
  refine ⟨Submodule.liftQ _ g (ker.symm ▸ le_sup_left), ?_, ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hg x
    exact ⟨Cok.mk _ y,rfl⟩
  · have eq : (LinearMap.range (linearCombination Z z)).mkQ.comp (mulP p _ n) =
        (mulP p (Debt D z) n).comp (Submodule.mkQ _) :=
      LinearMap.ext fun x => map_smul (Cok.mk (linearCombination Z z)) ((p : Z)^n) x
    rw [LinearMap.exact_iff,Submodule.ker_liftQ,ker,Submodule.map_sup,Submodule.mkQ_map_self,
      bot_sup_eq,← LinearMap.range_comp,eq,LinearMap.range_comp,Submodule.range_mkQ,
      Submodule.map_top]

end Chart

open IsLocalRing

/- Uniform bound on unit index => Debt (cokernel of columns)
finite by Krull intersection. -/
private theorem debt_finite (t : ∀ i, Chart D z i)
    {B : ℕ} (pos : 0 < B) (b : ∀ᶠ i in atTop, Nat.card (t i).Index ∣ B) :
    Finite (Debt D z) := by
  refine (finite_length_z p _).mpr (length_of_tors (fun x => ?_))
  refine ⟨B, by exact_mod_cast pos.ne', ?_⟩
  rw [← Submodule.mem_bot Z, ← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson
    (maximalIdeal Z), Submodule.mem_iInf]
  intro k
  obtain ⟨i,bi,ki⟩ := (b.and (eventually_ge_atTop k)).exists
  obtain ⟨g,-,eg⟩ := (t i).index_exact
  obtain ⟨y,hy⟩ := (eg ((B : Z) • x)).mp (by
    rw [map_smul,Nat.cast_smul_eq_nsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard _).trans bi))
  rw [← hy]
  change (p : Z)^i • y ∈ _
  refine Submodule.smul_mem_smul ?_ trivial
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ ki
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]

private theorem dies (A : Type) [AddCommGroup A] [Module Z A] [Finite A] :
    ∀ᶠ i in atTop, mulP p A i = 0 := by
  filter_upwards [eventually_ge_atTop (Module.length Z A).toNat] with i hi
  refine LinearMap.ext fun x => ?_
  change (p : Z)^i • x = 0
  rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
  apply (addOrderOf_dvd_natCard x).trans
  rw [card_length_z p A Module.length_ne_top]
  exact pow_dvd_pow _ hi

/-- Actual identifications with unit/class sides at high precision. -/
private theorem precise (t : ∀ i, Chart D z i) [Finite (Debt D z)] [Finite (D.Defect Z)] :
    ∀ᶠ i in atTop, Nonempty (Debt D z ≃ₗ[Z] (t i).Index) ∧
      Nonempty ((t i).Class ≃ₗ[Z] D.Defect Z) := by
  filter_upwards [dies (p := p) (Debt D z), dies (p := p) (D.Defect Z)] with i hd hf
  constructor
  · obtain ⟨g,hg,ker⟩ := (t i).index_exact
    rw [hd,LinearMap.exact_iff,LinearMap.range_zero,LinearMap.ker_eq_bot] at ker
    exact ⟨LinearEquiv.ofBijective g ⟨ker,hg⟩⟩
  · obtain ⟨e⟩ := (t i).class_iso
    rw [Bad,hf,LinearMap.ker_zero] at e
    exact ⟨e.trans (LinearEquiv.ofTop _ rfl)⟩

/-- Single-component conclusion: index equals class number times
an integer (eventually), unit credit if that integer is 1.
Massaging this predicate instead of carrying the chart types around
facilitates summing over components. -/
def Rule (a b : ℕ → ℕ) (P : Prop) : Prop :=
  ∀ (B : ℕ), 0 < B → (∀ᶠ i in atTop, a i ∣ B) →
  ∃ k, (k = 1 → P) ∧ ∀ᶠ i in atTop, a i = k * b i

open IsDiscreteValuationRing

/-- Single-component force: if bounded, Debt finite so
volume nonzero by ranks; exact cost formula then gives
k = p^valuation(credit). -/
theorem rule (size : D.Size (Fintype.card L))
    {h : Z} (cred : D.Credit (fun j => (z j).val) h)
    (t : ∀ i, Chart D z i) :
    Rule (fun i => Nat.card (t i).Index) (fun i => Nat.card (t i).Class)
      (D.volume ≠ ⊥ ∧ IsUnit h) := by
  intro B pos b
  have := debt_finite t pos b
  have short : Module.length Z (Debt D z) ≠ ⊤ := Module.length_ne_top
  have vol : D.volume ≠ ⊥ := by
    rw [D.volume_finrank size]
    apply le_antisymm _ (D.le_finrank size)
    rw [← (LinearMap.range (linearCombination Z z)).finrank_quotient_add_finrank,
      Module.finrank_eq_zero_iff.mpr (tors_of_length short), zero_add, ← Module.finrank_pi Z]
    exact LinearMap.finrank_range_le _
  have cost : Module.length Z (Debt D z) = addVal Z h + Module.length Z (D.Defect Z) := by
    have w := D.credit_cost Z (z := z) size vol cred
    rw [Algebra.norm_self] at w
    exact w
  rw [cost] at short
  obtain ⟨qh,qd⟩ := WithTop.add_ne_top.mp short
  have := (finite_length_z p _).mpr qd
  refine ⟨p.val ^ (addVal Z h).toNat, fun one => ⟨vol, ?_⟩, ?_⟩
  · rw [← addVal_eq_zero_iff, ← _root_.ENat.natCast_toNat qh]
    congr 1
    exact (pow_right_strictMono₀ p.prop.one_lt).injective (one.trans (pow_zero _).symm)
  · filter_upwards [precise t] with i hi
    obtain ⟨⟨e⟩,⟨f⟩⟩ := hi
    rw [← Nat.card_congr e.toEquiv,Nat.card_congr f.toEquiv,
      card_length_z p _ Module.length_ne_top,card_length_z p _ qd,cost,ENat.toNat_add qh qd,
      pow_add]

theorem force {I : Type} [Fintype I] {a b : I → ℕ → ℕ} {P : I → Prop}
    (r : ∀ i, Rule (a i) (b i) (P i)) (B : ℕ) (pos : 0 < B)
    (h : ∀ᶠ n in atTop, ∏ i, a i n = B ∧ ∏ i, b i n = B) : ∀ i, P i := by
  have hb (i) : ∀ᶠ n in atTop, a i n ∣ B := by
    filter_upwards [h] with n hn
    rw [← hn.1]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk he using fun i => r i B pos (hb i)
  obtain ⟨n,⟨ha,hb'⟩,eq⟩ := (h.and (eventually_all.mpr he)).exists
  simp only [eq,Finset.prod_mul_distrib,hb'] at ha
  have pk : ∏ i, k i = 1 := mul_right_cancel₀ pos.ne' (ha.trans (one_mul _).symm)
  intro i
  apply hk i
  apply Nat.eq_one_of_dvd_one
  rw [← pk]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

end BSD.P6.Prim.Tune

end OAI.NumberTheory.BirchSwinnertonDyer
