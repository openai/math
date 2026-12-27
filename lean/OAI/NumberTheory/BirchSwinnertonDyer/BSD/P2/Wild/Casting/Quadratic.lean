module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Split/inert supply by simultaneous approximation
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

open Polynomial NumberField IntermediateField

@[expose] public def Splits (F : Level) (p : FPlace ℚ) : Prop :=
  ∀ w : Place F, w.below ℚ = .finite p → ∀ g : F.G, g • w = w → g = 1

/-- For any positive natural c, x² − x + c gives an imaginary quadratic level. -/
structure Form (c : ℕ) where
  F : Level
  two : F.degree = 2
  x : 𝓞 F
  eq : x^2 - x + c = 0
  gen : ∀ g : F.G, g • x = x → g = 1

lemma formMonic (R : Type*) [CommRing R] [Nontrivial R] (c : ℕ) :
    (X^2 - X + (c : R[X])).Monic := by
  monicity!

lemma form {c : ℕ} (hc : 0 < c) : Nonempty (Form c) := by
  let P : ℚ[X] := X^2 - X + (c : ℚ[X])
  have m := formMonic ℚ c
  have d : P.natDegree = 2 := by unfold P; compute_degree!
  have irr : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [d])
    intro r hr
    simp [P,IsRoot] at hr
    nlinarith [sq_nonneg (r-1/2), show (1:ℚ) ≤ c by exact_mod_cast hc]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero Qbar P (by
    rw [degree_eq_natDegree m.ne_zero,d]; norm_num)
  have int : IsIntegral ℚ z := ⟨P,m,hz⟩
  let K := ℚ⟮z⟯
  have fd : Module.finrank ℚ K = 2 := by
    rw [adjoin.finrank int, ← minpoly.eq_of_irreducible_of_monic irr hz m, d]
  let y : K := ⟨z,mem_adjoin_simple_self ℚ z⟩
  have eq : y^2 - y + c = 0 := by
    apply K.val.injective
    simpa [P,y] using hz
  have tc : IsTotallyComplex K := by
    constructor
    intro v
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hv
    let f := InfinitePlace.embedding_of_isReal hv
    have e := congrArg f eq
    rw [map_add,map_sub,map_pow,map_natCast,map_zero] at e
    nlinarith [sq_nonneg (f y-1/2), show (1:ℝ) ≤ c by exact_mod_cast hc]
  have : Algebra.IsQuadraticExtension ℚ K := ⟨fd⟩
  have : IsGalois ℚ K := {}
  let F : Level := ⟨{ toIntermediateField := K, isGalois := this }, tc⟩
  have yi : IsIntegral ℤ y :=
    ⟨_,formMonic ℤ c,by simpa using eq⟩
  let x : 𝓞 F := ⟨y,yi⟩
  refine ⟨F,fd,x,Subtype.ext eq, ?_⟩
  intro g hg
  have e : g.toAlgHom = AlgHom.id ℚ _ := by
    apply adjoin_algHom_ext ℚ
    rintro _ rfl
    exact congrArg (fun x : 𝓞 F => (x : F)) hg
  exact AlgEquiv.ext (fun a => by exact (DFunLike.congr_fun e a : g.toAlgHom a = _))

namespace Form
variable {c : ℕ} (T : Form c)

lemma other {g : T.F.G} (ne : g ≠ 1) : g • T.x = 1 - T.x := by
  have eq := congrArg (MulSemiringAction.toRingHom _ _ g) T.eq
  have swapped : (g • T.x)^2 - g • T.x + c = 0 := by
    rw [map_add,map_sub,map_pow,map_natCast,map_zero] at eq
    exact eq
  have prod : (g • T.x - T.x) * (g • T.x - (1 - T.x)) = 0 := by
    linear_combination swapped - T.eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
    (fun e => ne (T.gen g (sub_eq_zero.mp e))))

lemma split (p : FPlace ℚ) (dvd : (p.p : ℕ) ∣ c) : Splits T.F p := by
  rintro (v | _) e g hg
  swap; · cases e
  replace e := Place.finite.inj e
  have pv : v.p = p.p := by rw [← e,v.p_below ℚ]
  have h : g • v.asIdeal = v.asIdeal :=
    FPlace.mem_decompOver.mpr (Place.finite.inj hg)
  by_contra ne
  have xy : T.x * (1 - T.x) = c := by linear_combination - T.eq
  have mem : T.x * (1 - T.x) ∈ v.asIdeal := by rwa [xy,v.natCast_mem,pv]
  have prime : v.asIdeal.IsPrime := inferInstance
  have move {x} (hx : x ∈ v.asIdeal) : g • x ∈ v.asIdeal := by
    rw [← h]
    exact Ideal.smul_mem_pointwise_smul _ _ _ hx
  apply prime.ne_top
  rw [Ideal.eq_top_iff_one, ← sub_add_cancel (1 : 𝓞 T.F) T.x]
  rcases prime.mem_or_mem mem with m|m
  · exact v.asIdeal.add_mem (T.other ne ▸ move m) m
  · refine v.asIdeal.add_mem m ?_
    simpa [smul_sub,T.other ne] using move m

lemma inertAt (v : FPlace T.F)
    (no : ∀ a : ZMod v.p, a-a^2 ≠ c) : inert v := by
  let k := 𝓞 T.F ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field _
  let f : 𝓞 T.F →+* k := Ideal.Quotient.mk _
  have : CharP k v.p := ⟨fun n => by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.trans (v.natCast_mem _)⟩
  have : Fact (Nat.Prime v.p) := ⟨v.p.2⟩
  let z : ZMod v.p →+* k := ZMod.castHom dvd_rfl k
  have ne : (f T.x)^(v.p : ℕ) ≠ f T.x := by
    intro eq
    have m : f T.x ∈ z.fieldRange :=
      SetLike.le_def.mp bot_le ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr eq)
    obtain ⟨a,ha⟩ := m
    apply no a
    apply z.injective
    rw [map_sub,map_pow,ha, map_natCast]
    have b := congrArg f T.eq
    rw [map_add,map_sub,map_pow,map_natCast,map_zero] at b
    linear_combination -b
  have e : f (v.frobOver ℚ • T.x) = (f T.x)^(v.p : ℕ) := by
    rw [← map_pow]
    apply Ideal.Quotient.eq.mpr
    simpa [v.below_rat] using! v.frobOver_pow ℚ 1 T.x
  have fn : v.frobOver ℚ ≠ 1 := by
    intro h
    rw [h, one_smul] at e
    exact ne e.symm
  refine ⟨le_bot_iff.mp ?_,fn⟩
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra gn
  apply ne
  rw [← e,T.other fn, ← T.other gn]
  exact Ideal.Quotient.eq.mpr (hg T.x)

end Form

lemma coefficient (p q : FPlace ℚ) (ne : p ≠ q) :
    ∃ c : ℕ, 0 < c ∧ (p.p : ℕ) ∣ c ∧ ∀ a : ZMod q.p, a-a^2 ≠ c := by
  have : Fact (Nat.Prime q.p) := ⟨q.p.2⟩
  obtain ⟨d,no⟩ : ∃ d, ∀ a : ZMod q.p, a-a^2 ≠ d := by
    by_contra! h
    have inj : Function.Injective fun a : ZMod q.p => a-a^2 := Finite.injective_iff_surjective.mpr h
    exact zero_ne_one (inj (by simp))
  have nz : ((p.p : ℕ) : ZMod q.p) ≠ 0 := by
    intro eq
    have dvd := (ZMod.natCast_eq_zero_iff ..).mp eq
    have qp : q.p = p.p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.p.2 p.p.2).mp dvd)
    apply ne
    rw [← p.below_self, ← q.below_self,FPlace.below_rat,FPlace.below_rat,qp]
  let r := d / p.p
  use p.p * (r.val + q.p), Nat.mul_pos p.p.2.pos (Nat.add_pos_right _ q.p.2.pos), dvd_mul_right ..
  simpa [r,mul_div_cancel₀ d nz] using no

public theorem split_test (p : FPlace ℚ) (u : Place ℚ) (ne : Place.finite p ≠ u) :
    ∃ (F : Level) (w : Place F), Glass w ∧ w.below ℚ = u ∧ Splits F p := by
  cases u with
  | finite q =>
    obtain ⟨c,hc,dvd,no⟩ := coefficient p q (ne ∘ congrArg Place.finite)
    obtain ⟨T⟩ := form hc
    obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ T.F q
    have pv : v.p = q.p := by rw [← hv,v.p_below ℚ]
    exact ⟨T.F,.finite v,.prime v T.two (T.inertAt v (by rwa [pv])), congrArg _ hv,T.split p dvd⟩
  | infinite r =>
    obtain ⟨T⟩ := form p.p.2.pos
    obtain ⟨v,hv⟩ := IPlace.below_surjective ℚ T.F r
    exact ⟨T.F,.infinite v,.arch v T.two, congrArg _ hv,T.split p dvd_rfl⟩

public theorem some_test (u : Place ℚ) :
    ∃ (F : Level) (w : Place F), Glass w ∧ w.below ℚ = u := by
  obtain ⟨p,ne⟩ : ∃ p, Place.finite p ≠ u := by
    cases u with
    | finite q =>
      obtain ⟨p,h⟩ := exists_ne q
      exact ⟨p,h ∘ Place.finite.inj⟩
    | infinite _ => exact ⟨Classical.ofNonempty,by simp⟩
  obtain ⟨F,w,g,h,-⟩ := split_test p u ne
  exact ⟨F,w,g,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
