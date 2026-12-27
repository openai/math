module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Balance

/-!
# Transferring determinant identity to minimal length

We compute the index cost for forgetting the real boundary.
We also package the final step away from two, given an auxiliary
Galois element and the cancellation rule on lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Function CategoryTheory CRep
open LinearMap (toSpanSingleton)
open Fintype (linearCombination)
open Nat (Primes)
open scoped nonZeroDivisors

variable {R : Type} [CommRing R]
    (T : Submonoid R)
    {A B C D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- Canonical inclusion into localized module. -/
abbrev shift := (Port.std T A).inb

theorem shifted (f : A →ₗ[R] B) (x : A) :
    localized T f (shift T x) = shift T (f x) := Port.on_inb ..

theorem shift_smul (r : R) (x : A) :
    shift T (r • x) = algebraMap R (Localization T) r • shift T x := by
  rw [algebraMap_smul,map_smul]

theorem localized_square {f : A →ₗ[R] B} {g : B →ₗ[R] D}
    {i : A →ₗ[R] C} {j : C →ₗ[R] D}
    (h : ∀ x, g (f x) = j (i x)) (x) :
    localized T g (localized T f x) = localized T j (localized T i x) := by
  unfold localized
  rw [← LinearMap.comp_apply,Port.comp,← LinearMap.comp_apply,Port.comp,
    show g.comp f = j.comp i from LinearMap.ext h]

theorem localized_inj {f : A →ₗ[R] B} (h : Injective f) :
    Injective (localized T f) := Port.inject _ _ h

theorem localized_surj {f : A →ₗ[R] B}
    (h : ∀ x : B, ∃ r ∈ T, r • x ∈ f.range) :
    Surjective (localized T f) := by
  rw [← idx_zero_iff, localized, ← Port.cok]
  apply gauge_zero
  intro x
  obtain ⟨y,rfl⟩ := Cok.onto f x
  obtain ⟨r,hr,e⟩ := h y
  exact ⟨r,hr,by rw [← map_smul,Cok.zero_iff]; exact e⟩

theorem shifted_exact {x : A} {f : A →ₗ[R] B}
    (h : Exact (toSpanSingleton R _ x) f) :
    Exact (toSpanSingleton (Localization T) _ (shift T x)) (localized T f) := by
  rw [shift, ← Port.singleton]
  exact Port.ex _ _ _ h

theorem Plain.localized (h : Plain R A) :
    Plain (Localization T) (LocalizedModule T A) := by
  intro r hr x hx
  obtain ⟨s,u,a,e⟩ := (Port.scal T).clear_denom r
  change s * r = algebraMap R _ a at e
  have na : a ≠ 0 := by
    rintro rfl
    rw [map_zero, ← mul_zero s] at e
    exact hr (u.mul_left_cancel e)
  have j : Injective (LinearMap.lsmul R A a) :=
    (injective_iff_map_eq_zero _).mpr (h a na)
  refine localized_inj T j ?_
  rw [map_zero, Length.localized, Port.map_lsmul, ← e]
  exact (mul_smul ..).trans (by rw [hx,smul_zero])

/-- Functional after localization. -/
abbrev leveled (f : A →ₗ[R] R) :=
  (Port.std T A).map (Port.scal T) f

theorem leveled_on (f : A →ₗ[R] R) (x : A) :
    leveled T f (shift T x) = algebraMap R _ (f x) :=
  Port.on_inb ..

variable {S : Finset Primes} (M : CRep R (GalS ℚ S))
local notation "c" => GalS.proj ℚ S qbarConj

theorem c_sq : c * c = 1 := by
  rw [← map_mul,qbarConj_mul_qbarConj,map_one]

theorem forget_zero (z : M.Pr) :
    forgetPr M z = 0 ↔ ∃ x, ∀ g, M.ρ g x - x = z.val g :=
  (H1.mk_eq_zero_iff _).trans (exists_congr fun _ => DFunLike.ext_iff)

theorem forget_double (x : M.H1) : (2 : R) • x ∈ (forgetPr M).range := by
  cases x with
  | mk z =>
    have h : M.ρ c (z c) = -z c :=
      eq_neg_of_add_eq_zero_right (by rw [← z.mul, c_sq, z.one])
    let y := (2 : R) • z + M.coboundary (z c)
    have hy : y c = 0 := by
      simp only [y, Z1.add_apply, coboundary_apply, h, two_smul]
      abel
    refine ⟨⟨y,y.property,hy⟩,?_⟩
    change H1.mk y = _
    simp [y]

theorem forget_onto (h : (2:R) ∈ T) : Surjective (localized T (forgetPr M)) :=
  localized_surj T (fun x => ⟨_,h,forget_double M x⟩)

def diff (g : GalS ℚ S) : M →ₗ[R] M :=
  M.ρ g - LinearMap.id

def watch (g : GalS ℚ S) : M.Pr →ₗ[R] M :=
  (LinearMap.proj g).comp M.Pr.subtype

/-- Generator y of the real direction with first column Y. -/
structure Anchor (y : M) (Y : M.Pr) : Prop where
  boundary (g) : M.ρ g y - y = Y.val g
  spans (x) : M.ρ c x = x → ∃ a : R, a • y = x
  dual : ∃ r : M →ₗ[R] R, r y = 1

namespace Anchor
variable {M} {y : M} {Y : M.Pr} (h : Anchor M y Y)
include h

theorem forget_exact : Exact (toSpanSingleton R _ Y) (forgetPr M) := by
  intro z
  constructor
  · rw [forget_zero]
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := h.spans x (sub_eq_zero.mp ((hx c).trans z.property.2))
    refine ⟨a, Subtype.ext (funext fun g => ?_)⟩
    change a • Y.val g = z.val g
    rw [← hx, map_smul, ← smul_sub,h.boundary]
  · rintro ⟨a,rfl⟩
    change forgetPr M (a • Y) = _
    rw [map_smul, (forget_zero M Y).mpr ⟨y,h.boundary⟩, smul_zero]

theorem spot (g : GalS ℚ S) :
    localized T (watch M g) (shift T Y) =
      localized T (diff M g) (shift T y) := by
  rw [shifted, shifted]
  exact congrArg _ (h.boundary g).symm

variable {T} {g : GalS ℚ S}

theorem retraction (b : Bijective (localized T (diff M g))) :
    ∃ re : LocalizedModule T M.Pr →ₗ[Localization T] Localization T, re (shift T Y) = 1 := by
  obtain ⟨r,hr⟩ := h.dual
  let e := LinearEquiv.ofBijective _ b
  refine ⟨(leveled T r).comp (e.symm.toLinearMap.comp (localized T (watch M g))),?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.spot T]
  change leveled T r (e.symm (e _)) = _
  rw [e.symm_apply_apply, leveled_on, hr,map_one]

end Anchor

open IsDiscreteValuationRing

theorem plain_pr (h : Plain R M) : Plain R M.Pr :=
  fun _ ne _ e => Subtype.ext (funext fun g => h _ ne _ (congrFun (congrArg Subtype.val e) g))

variable {M}

/-- Localized index of a pair of columns. -/
abbrev pairIndex (y z : A) :=
  gauge T (A ⧸ Submodule.span R (Set.range ![y,z]))

/-- Ordinary degree-one class after localization. -/
abbrev entry (z : M.Pr) := shift T (forgetPr M z)

theorem boundary_cost {y : M} {Y z : M.Pr} (h : Anchor M y Y)
    (li : LinearIndependent R ![Y,z]) :
    Firm (Localization T) (entry T z) ∧
      pairIndex T Y z + gauge T (Cok (forgetPr M)) =
        colIndex (Localization T) (entry T z) := by
  let a := Port.std T M.Pr
  have e : a.inb ∘ ![Y,z] = ![shift T Y,shift T z] :=
    funext fun w => by fin_cases w <;> rfl
  have cost := drop_column _ (shift T z) _ (shifted_exact T h.forget_exact)
    (by rw [← e, ← Port.lc]
        exact Port.inject _ _ (linearIndependent_iff_injective_fintypeLinearCombination.mp li))
  rw [shifted] at cost
  rw [pairIndex, a.quot_span, a.cok (Port.std T _), e]
  exact cost

theorem entry_smul (r : R) (z : M.Pr) :
    entry T (r • z) = algebraMap R (Localization T) r • entry T z := by
  unfold entry
  rw [map_smul, shift_smul]

variable [IsDomain R]
    {y : M} {Y : M.Pr}
    (v : Ideal R) [v.IsPrime] [IsDiscreteValuationRing (Localization v.primeCompl)]

local notation "U" => v.primeCompl
local notation "O" => Localization U
local notation "j" => algebraMap R O
local notation "μ" => gauge U

theorem transfer (hh : v.height = 1) (two : (2:R) ∉ v)
    (h : Anchor M y Y) (plain : Plain R M)
    {z : M.Pr} {fee b : R} (hb : b ≠ 0)
    (cap : Captures M Y (fee • z) b)
    {g : GalS ℚ S}
    (good : Bijective (localized U (diff M g)))
    (cost : Firm O (entry U z) ∧ Converts (pairIndex U Y (fee • z)) (μ (M.plusH 2))
      (colIndex O (entry U z)) (μ C))
    {V : Type} (r : V → R) (prim : ∃ w, r w = 1) :
    Settled LinearMap.id (entry U z) (j b)
      (fun w => j (r w)) (LocalizedModule U C) := by
  obtain ⟨eq,hd⟩ := cap.at_prime v hh
  change _ = toll U b + _ at eq
  rw [toll_eq, add_comm] at eq
  obtain ⟨re,hr⟩ := h.retraction good
  exact balance
    (plain_drop _ _ (shifted_exact U h.forget_exact) (forget_onto U M two)
      re hr ((plain_pr M plain).localized U))
    cost.1 ((map_ne_zero_iff _ (IsLocalization.injective O v.primeCompl_le_nonZeroDivisors)).mpr hb)
    ((cost.2.excess _).mp eq) (cost.2.debt.mp hd)
    _ (prim.imp fun w hw => by rw [hw,map_one])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
