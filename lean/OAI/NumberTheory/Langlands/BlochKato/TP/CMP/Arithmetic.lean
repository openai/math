module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Twos
import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia
import OAI.NumberTheory.Langlands.UnramRadical
import OAI.NumberTheory.Langlands.MaxUnram
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Two arithmetic facts for Film

Levels unramified almost everywhere; local signs for the dyadic step.
At ∞ and 2 use √(-3). At odd p use a nonsquare in the residue field,
giving triviality on inertia. Finally √(-3) is ramified at 3,
giving reach.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

open Function Finset Filter IntermediateField
open scoped Classical

public theorem levels_factor (N : Level) :
    ∀ᶠ S : Finset VPlace in atTop, ∀ g, GS.pi S g = 1 → g ∈ N := by
  have h := mem_cofinite.mp (FinPlace.eventually_inertia N.toOpenSubgroup)
  filter_upwards [eventually_ge_atTop (h.toFinset.image FinPlace.toPlace)]
    with S hS g hg
  apply GC.Kill.mem (GS.gens S) N.toSubgroup N.isClosed _ hg
  rintro _ ⟨v,m,σ,s,rfl⟩
  by_contra e
  exact m (hS (mem_image_of_mem _ (h.mem_toFinset.mpr (fun hv => e (hv σ s)))))

noncomputable section
namespace Sign

open Langlands

variable (d : ℤ)

def y : AlgClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq (d : AlgClosure ℚ) (by decide : 0 < 2)).choose

lemma sq : y d ^ 2 = d := (IsAlgClosed.exists_pow_nat_eq _ (by decide)).choose_spec

variable (g k : AbsGal ℚ)

lemma two : g (y d) = y d ∨ g (y d) = -y d := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, sq, map_intCast]

def lev : Level where
  toSubgroup := MulAction.stabilizer (AbsGal ℚ) (y d)
  isOpen' := stabilizer_isOpen_of_isIntegral _
  isNormal' := ⟨by
    intro g e k
    change g (y d) = y d at e
    change k (g (k.symm (y d))) = y d
    rw [show g (k.symm (y d)) = k.symm (y d) from ?_, k.apply_symm_apply]
    rcases two d k.symm with h|h
    · rw [h, e]
    · rw [h, map_neg, e]⟩

def χ (g : AbsGal ℚ) : Bool := decide (g (y d) ≠ y d)

lemma kernel : χ d g = false ↔ g ∈ lev d := by
  change _ ↔ g (y d) = y d
  simp [χ]

lemma pair : g (y d) = k (y d) ↔ χ d g = χ d k := by
  refine ⟨fun e => by simp [χ,e], fun h => ?_⟩
  have e : g (y d) = y d ↔ k (y d) = y d := by
    change g ∈ lev d ↔ k ∈ lev d
    rw [← kernel, ← kernel, h]
  by_cases m : g (y d) = y d
  · rw [m,e.mp m]
  · rw [(two d g).resolve_left m,(two d k).resolve_left (e.not.mp m)]

lemma inv : χ d g⁻¹ = χ d g := by
  rw [Bool.eq_iff_iff, ← not_iff_not]
  simp [kernel]

lemma mul : χ d (g*k) = Bool.xor (χ d g) (χ d k) := by
  suffices χ d (g*k) = false ↔ χ d g = χ d k by
    revert this
    cases χ d (g*k) <;> cases χ d g <;> cases χ d k <;> decide
  rw [kernel, ← inv d g, ← pair]
  change g (k (y d)) = y d ↔ g.symm (y d) = _
  symm
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

lemma lc : IsLocallyConstant (χ d) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  rintro (_|_)
  · have e : χ d ⁻¹' {false} = (lev d : Set (AbsGal ℚ)) := Set.ext fun g => kernel d g
    exact e.symm ▸ (lev d).isOpen
  · have e : χ d ⁻¹' {true} = (lev d : Set (AbsGal ℚ))ᶜ := by ext; simp [← kernel]
    rw [e]
    exact (lev d).isClosed.isOpen_compl

lemma cubic : Album.Cubic (lev (-3)) := by
  intro g h
  change g (y (-3)) = y (-3)
  have n := sq (-3)
  push_cast at n
  have e := h ((y (-3)-1)/2) (by linear_combination ((y (-3)-3)/8) * n)
  rw [map_div₀, map_sub, map_one, map_ofNat] at e
  linear_combination 2 * e

variable (v : VPlace)

lemma local_ker (σ) : χ d (v.loc.galMap σ) = false ↔ σ (v.loc.bar (y d)) = v.loc.bar (y d) := by
  rw [kernel, ← ClosureHom.bar_galMap, v.loc.bar.injective.eq_iff]
  rfl

lemma active (h : ∀ x : v.Comp, x^2 ≠ d) :
    ∃ σ, χ d (v.loc.galMap σ) = true := by
  by_contra! e
  simp only [Bool.not_eq_true, local_ker] at e
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr e
  apply h x
  apply (algebraMap v.Comp (AlgClosure v.Comp)).injective
  rw [map_pow,hx, ← map_pow,sq,map_intCast,map_intCast]

variable (q : FinPlace ℚ) (p : ℕ) [Fact p.Prime] [Fact (q.p.val = p)]

lemma nonsquare {R : Type} [Ring R] (f : ℤ_[p] →+* R) (h : ∀ x : R, x^2 ≠ d)
    (x : q.Comp) : x^2 ≠ d := by
  intro e
  let y := q.ratCompEquiv p x
  have ey : y^2 = d := by rw [← map_pow, e,map_intCast]
  have n : ‖y‖^2 ≤ 1 := by rw [← norm_pow,ey]; exact Padic.norm_int_le_one d
  let z : ℤ_[p] := ⟨y, by nlinarith⟩
  have ez : z^2 = d := by apply Subtype.ext; simpa using ey
  exact h (f z) (by rw [← map_pow,ez,map_intCast])

lemma dyadic (he : q.p.val = 2) (x : q.Comp) : x^2 ≠ ((-3:ℤ) : q.Comp) := by
  have : Fact (q.p.val = 2) := ⟨he⟩
  exact nonsquare _ q 2 (PadicInt.toZModPow 3) (by decide) x

lemma residue (hp : 3 ≤ p) : ∃ d : ℤ, (∀ x : ZMod p, x^2 ≠ d) ∧ ‖(d : ℚ_[p])‖ = 1 := by
  have h : ¬ Surjective (fun x : ZMod p => x^2) := by
    intro hs
    have hi := Finite.injective_iff_surjective.mpr hs
    have e : (1:ZMod p) = -1 := hi (by simp)
    have z : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by
      push_cast
      linear_combination e)
    have := Nat.le_of_dvd (by decide : 0 < 2) z
    omega
  unfold Surjective at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  let d : ℤ := a.val
  have e : (d : ZMod p) = a := by simp [d]
  refine ⟨d, by rw [e]; exact ha, (Padic.norm_int_le_one d).eq_or_lt.resolve_right ?_⟩
  rw [Padic.norm_intCast_lt_one_iff, ← CharP.intCast_eq_zero_iff (ZMod p), e]
  exact fun he => ha 0 (by rw [he]; ring)

def Calm : VPlace → Prop
  | .infinite _ => d = -3
  | .finite q => if 3 ≤ q.p.val then ‖(d : q.Comp)‖ = 1 else d = -3

lemma pick : ∃ d : ℤ, (∀ x : v.Comp, x^2 ≠ d) ∧ Calm d v := by
  cases v with
  | infinite v =>
    refine ⟨-3,fun x e => ?_, rfl⟩
    change (x : v.Comp)^2 = _ at e
    have h := congrArg v.ratCompEquiv e
    rw [map_pow,map_intCast] at h
    push_cast at h
    nlinarith
  | finite q =>
    simp only [Calm]
    split
    · rename_i hp
      obtain ⟨d,h,n⟩ := residue _ hp
      refine ⟨d,nonsquare d q q.p.val PadicInt.toZMod h,?_⟩
      rw [← q.norm_ratCompEquiv q.p.val, map_intCast, n]
    · exact ⟨_,dyadic q (by have := q.p.prop.two_le; omega),rfl⟩

def num := (pick v).choose

lemma inert :
    (∀ σ ∈ AbsGal.inertia q.Comp, χ d (q.loc.galMap σ) = false) ↔
      q.loc.bar (y d) ∈ maxUnram q.Comp := by
  rw [maxUnram,mem_fixedField_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => local_ker d q _

lemma bar_norm : ‖q.loc.bar (y d)‖^2 = ‖(d : q.Comp)‖ := by
  rw [← norm_pow, ← map_pow, sq,map_intCast,
    ← norm_algebraMap' (AlgClosure q.Comp) (d : q.Comp), map_intCast]

lemma calm : Calm (num v) v := (pick v).choose_spec.2

lemma quiet (hp : 3 ≤ q.p.val) :
    ∀ σ ∈ AbsGal.inertia q.Comp, χ (num q) (q.loc.galMap σ) = false := by
  rw [inert]
  apply mem_maxUnram_of_pow (n := 2)
  · have n : ‖((num q) : q.Comp)‖ = 1 := (ite_eq_left hp).mp (calm q)
    nlinarith [bar_norm (num q) q, norm_nonneg (q.loc.bar (y (num q)))]
  · rw [q.resChar_comp]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  · rw [← map_pow,sq,map_intCast]
    exact intCast_mem _ _

def three : FinPlace ℚ := FinPlace.ratEquiv.symm ⟨3,by decide⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma three_eq : three.p.val = 3 := by simp [three]

lemma ram : ∃ σ ∈ AbsGal.inertia three.Comp, χ (-3) (three.loc.galMap σ) = true := by
  have : Fact (three.p.val = 3) := ⟨three_eq⟩
  by_contra! h
  simp only [Bool.not_eq_true, inert] at h
  obtain ⟨x,e⟩ := exists_norm_eq_maxUnram h
  let z := three.ratCompEquiv 3 x
  have n := bar_norm (-3) three
  have p := three.norm_p
  rw [three_eq] at p
  rw [e] at n
  norm_num at p n
  have s : ‖z‖^2 = 1/3 := by simpa [z] using n.trans p
  have k := z.norm_lt_pow_iff_norm_le_pow_sub_one 0
  norm_num at k
  nlinarith [k.mp (by nlinarith),norm_nonneg z]

def signs : Signs where
  N := lev (-3)
  cubic := cubic
  χ v := χ (num v)
  mul _ := mul _
  lc _ := lc _
  active v := active _ v (pick v).choose_spec.1
  quiet v := by
    by_cases e : num v = -3
    · exact .inl fun g m => by rw [e,kernel]; exact m
    · have h := calm v
      cases v with
      | infinite _ => exact (e h).elim
      | finite q =>
        simp only [Calm] at h
        split at h
        · rename_i hp
          exact .inr ⟨q,rfl,hp,quiet q hp⟩
        · exact (e h).elim
  place := three
  reach g := by
    change ∃ σ, χ (num three) (three.loc.galMap σ) = false ∧
      (three.loc.galMap σ)⁻¹ * g ∈ lev (-3)
    cases h : χ (-3) g with
    | false =>
      use 1
      rw [map_one,inv_one, one_mul,kernel]
      exact ⟨one_mem _,(kernel ..).mp h⟩
    | true =>
      obtain ⟨σ,m,e⟩ := ram
      refine ⟨σ,quiet three three_eq.ge σ m,?_⟩
      rw [← kernel,mul,inv,e,h]; rfl

end Sign

public theorem signs : Nonempty Signs := ⟨Sign.signs⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
