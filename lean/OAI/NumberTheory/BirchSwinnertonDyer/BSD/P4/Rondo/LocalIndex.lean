module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.Dyad.Dyad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.IndexDef
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.IndexBasic

/-!
# Circle local index
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open Common Common.GS CategoryTheory

section Counting

variable (F : Type) [Field F] [NeZero (2 : F)]

omit [NeZero (2:F)] in
lemma re_ne {x : Loop F} (hx : x ≠ 0) : 1 - (z x).re ≠ 0 := by
  intro h
  have hr := (sub_eq_zero.mp h).symm
  have hi : (z x).im = 0 := by simpa [hr] using equation x
  exact hx (z_inj (QuadraticAlgebra.ext hr hi))

lemma stereographic (t : F) (ht : t^2 ≠ -1) :
    ∃ x : Loop F, x ≠ 0 ∧ (z x).im = t * (1 - (z x).re) := by
  let d := (2 : F) / (t^2 + 1)
  have hn : t^2+1 ≠ 0 := mt eq_neg_of_add_eq_zero_left ht
  have hd : d * (t^2+1) = 2 := div_mul_cancel₀ _ hn
  refine ⟨loop ⟨1-d,t*d⟩ (by
    rw [Plane.norm_formula]
    change (1-d)^2 + (t*d)^2 = 1
    linear_combination d * hd),?_,?_⟩
  · intro h
    have he : 1-d=1 := congrArg (fun x => (z x).re) h
    have : (2 : F) = 0 := by linear_combination -hd - (t^2+1) * he
    exact NeZero.ne _ this
  · exact congrArg (t * ·) (sub_sub_cancel ..).symm

lemma slopes : Nonempty ({x : Loop F // x ≠ 0} ≃ {t : F // t^2 ≠ -1}) := by
  let s (x : Loop F) := (z x).im / (1 - (z x).re)
  have hs {x : Loop F} (hx : x ≠ 0) (t) :
      s x = t ↔ (z x).im = t * (1 - (z x).re) := div_eq_iff (re_ne _ hx)
  have hd {x : Loop F} (hx : x ≠ 0) :
      (s x ^ 2 + 1) * (1 - (z x).re) = 2 := by
    apply mul_right_cancel₀ (re_ne _ hx)
    have h := equation x
    rw [(hs hx _).mp rfl] at h
    linear_combination h
  have hn {x : Loop F} (hx : x ≠ 0) : s x ^ 2 + 1 ≠ 0 :=
    (mul_ne_zero_iff.mp ((hd hx).symm ▸ (NeZero.ne (2:F)))).1
  have h {x : Loop F} (hx : x ≠ 0) : s x ^ 2 ≠ -1 := fun e => hn hx (by rw [e,neg_add_cancel])
  refine ⟨Equiv.ofBijective (fun x => ⟨_,h x.prop⟩) ⟨?_,?_⟩⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have e : s x = s y := congrArg Subtype.val e
    have hr : (z x).re = (z y).re := sub_right_injective (b := 1) (mul_left_cancel₀ (hn hx)
      ((hd hx).trans (by rw [e,hd hy])))
    have hi : (z x).im = (z y).im := by rw [(hs hx _).mp e, hr, ← (hs hy _).mp rfl]
    exact Subtype.ext (z_inj (QuadraticAlgebra.ext hr hi))
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,he⟩ := stereographic F t ht
    exact ⟨⟨x,hx⟩,Subtype.ext ((hs hx t).mpr he)⟩

lemma count [Finite F] :
    (Nat.card (Loop F) : ℤ) = Nat.card F - ZMod.χ₄ (Nat.card F) := by
  classical
  let := Fintype.ofFinite F
  have : Finite (Loop F) := Finite.of_injective (fun x => ((z x).re,(z x).im))
    (fun _ _ h => z_inj (QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
  let := Fintype.ofFinite (Loop F)
  have hF : ringChar F ≠ 2 := by
    intro h
    have := ringChar.spec F (ringChar F)
    exact NeZero.ne (2:F) (by simpa [h] using this.mpr (dvd_refl _))
  have h := quadraticChar_card_sqrts hF (-1)
  rw [quadraticChar_neg_one hF, Set.toFinset_card] at h
  have hc := Fintype.card_congr (slopes F).some
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,Fintype.card_subtype_compl] at hc
  change (Fintype.card {x : F // x ^ 2 = -1} : ℤ) = _ at h
  have := Fintype.card_pos (α := Loop F)
  have := Fintype.card_subtype_le (fun x:F => x^2 = -1)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  replace hc := congrArg (Nat.cast (R := ℤ)) hc
  rw [Nat.cast_sub (by assumption),Nat.cast_sub this,Nat.cast_one] at hc
  simp only [← Nat.card_eq_fintype_card] at hc h ⊢
  linear_combination hc - h

end Counting

variable (p : Nat.Primes)

local notation "K" => ℚ_[p]
local notation "O" => LocalInt K
local notation "k" => LocalRes K

lemma unit_two_local (hp : p.val ≠ 2) : IsUnit (2 : O) :=
  PadicInt.isUnit_iff.mpr (norm_two p hp)

lemma count_local (hp : p.val ≠ 2) :
    (Nat.card (Loop k) : ℤ) = p.val - ZMod.χ₄ p.val := by
  have he : Nat.card k = p.val := by
    let e : k ≃+* ZMod p := PadicInt.residueField
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
  have : NeZero (2 : k) := ⟨(unit_two (unit_two_local p hp) (algebraMap O k)).ne_zero⟩
  have : Finite k := Nat.finite_of_card_ne_zero (he.symm ▸ p.prop.ne_zero)
  rw [count,he]

open Neron.Impl

public lemma circle_index :
    HasLocalIndex p (C K) ((C ℚ).lieBasisOver K (axisBasis (by norm_num)))
      (1 - (ZMod.χ₄ p.val : ℚ) / p.val) := by
  set b : Module.Basis Unit K (C K).Lie := (C ℚ).lieBasisOver K (axisBasis (by norm_num))
  have hb (i : Unit) : b i = axis K := by
    unfold b
    erw [lieBasisOver_apply,axisBasis_apply]
    exact axis_baseChange _
  by_cases hp : p.val ≠ 2
  · obtain ⟨hs,hf,ht,-⟩ := properties (unit_two_local p hp)
    let M : GroupModel O (C K) := ⟨C O, 𝟙 _⟩
    have : M.scheme.IsSmooth := hs
    have : M.scheme.FiniteType := hf
    have : M.scheme.Separated := ht
    have he : 1 - (ZMod.χ₄ p.val : ℚ) / p.val =
        Nat.card (Loop k) / (p : ℚ)^(Fintype.card Unit) := by
      rw [Fintype.card_unit, pow_one, ← Int.cast_natCast (Nat.card _),
        count_local p hp,Int.cast_sub,Int.cast_natCast,sub_div,
        div_self (by exact_mod_cast p.prop.ne_zero)]
    rw [he]
    exact index_model M (axisBasis (unit_two_local p hp)) b
      (fun i => by rw [hb,axisBasis_apply]; exact axis_baseChange _) (include_inj p) (include_range p)
  · have h2 : p.val = 2 := not_ne_iff.mp hp
    obtain ⟨f,hf,hx,hc⟩ : ∃ f : ℤ_[p] →+ (C K).bounded, Function.Injective f ∧
        (C K).padicLog (f 1) = 4 • axis K ∧ Nat.card ((C K).bounded ⧸ f.range) = 4 := by
      obtain rfl : p = ⟨2,Nat.prime_two⟩ := Subtype.ext h2
      exact Dyad.four
    let e := AddEquiv.funUnique Unit ℤ_[p]
    let g := f.comp e.toAddMonoidHom
    have hg : g.range = f.range := by
      ext x
      exact (e.surjective.exists (p := fun a => f a = x)).symm
    rw [← hg] at hc
    have he : 1 - (ZMod.χ₄ p.val : ℚ) / p.val =
        Nat.card ((C K).bounded ⧸ g.range) / (p : ℚ)^(2 * Fintype.card Unit) := by
      rw [hc,h2,show ZMod.χ₄ (2:ℕ) = 0 from by decide]; norm_num
    rw [he]
    refine index_of_lattice b 2 g (hf.comp e.injective) ?_
      (Nat.finite_of_card_ne_zero (by rw [hc]; decide))
    rintro ⟨⟩
    rw [hb, show p.val ^ 2 = 4 from by rw [h2]; decide]
    exact hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
