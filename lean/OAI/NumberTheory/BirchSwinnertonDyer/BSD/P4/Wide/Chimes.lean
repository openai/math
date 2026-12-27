module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Roof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Marked quotient sections

Identifies with the bands at the places where we increased the pole.
At high poles this is just cokernel comparison; at any other poles,
increase away to reduce to the high case by disjointness.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

namespace BSD.P4.Wide
variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]
    {V : Type} {G : Twin B C} {X Z : Wide V C}
variable {o a p b : Pole V} {S : Set V} [Finite S]

/-- A finite family of bands. -/
abbrev bars (X : Wide V C) (i j : S → ℝ) :=
  ∏ᶜ fun v => (X.band v.val).B (i v) (j v)

namespace Roof

variable (R : Roof G X)

section
variable [Nontrivial V]

def chimes (S : Set V) [Finite S] (l : o ≤ a) :
    R.mark l ⟶ X.bars (fun v : S => -a v.val) (fun v => -o v.val) :=
  Pi.lift fun v => R.peek l v.val le_rfl le_rfl

@[reassoc] lemma chimes_π (l : o ≤ a) (v : S) :
    R.chimes S l ≫ Pi.π _ v = R.peek l v.val le_rfl le_rfl :=
  Pi.lift_comp_π ..

section high

open Category

private abbrev say (l : o ≤ a) (ha : X.High a) := (R.lit ha).inv ≫ R.light l

@[reassoc] private lemma say_chimes (l : o ≤ a) (ha : X.High a) (v : S) :
    R.say l ha ≫ R.chimes S l ≫ Pi.π _ v = X.read v.val (-o v.val) ha le_rfl := by
  rw [chimes_π,say,assoc,light_peek R l ha, Iso.inv_hom_id_assoc]

private lemma high_mono (l : o ≤ a) (z : ∀ w ∉ S, a w = o w) (ho : X.High o) :
    Mono (R.chimes S l) := by
  have ha := ho.mono l
  have := R.light_epi l ho
  apply Preadditive.mono_of_cancel_zero
  intro _ x hx
  rw [← cancel_epi (pullback.fst x (R.say l ha)), pullback.condition,comp_zero]
  let p := pullback.snd x (R.say l ha)
  obtain ⟨t,e⟩ := X.inc_kernel ho l p (by
    intro w
    by_cases h : w ∈ S
    · rw [← say_chimes R l ha (⟨w,h⟩ : S)]
      rw [← pullback.condition_assoc,← assoc x,hx]
      simp
    rw [Data.short_read _ _ _ _ (by rw [z w h]),comp_zero])
  unfold p at e
  suffices X.inc ho l ≫ R.say l ha = 0 by rw [← e,assoc,this,comp_zero]
  rw [← cancel_epi (R.lit ho).hom,say,← compat_assoc,
    Iso.hom_inv_id_assoc,(R.exact_left l).zero,comp_zero]

private lemma high_epi (l : o ≤ a) (ho : X.High o) : Epi (R.chimes S l) := by
  let := Fintype.ofFinite S
  apply Preadditive.epi_of_cancel_zero
  intro _ x h
  suffices ∀ v, Pi.ι _ v ≫ x = 0 by
    rw [← id_comp x,← FM.total_pi,Preadditive.sum_comp]
    simp only [assoc,this,comp_zero,Finset.sum_const_zero]
  intro v
  let p := o.update v.val (a v.val)
  have b : Bump v.val o p := .update (l _)
  have u : p ≤ a := update_le l le_rfl
  have hp := ho.mono b.le
  have e : -a v.val = -p v.val := by simp [p]
  have f : X.inc hp u ≫ R.say l (ho.mono l) ≫ R.chimes S l =
      X.read v.val (-o v.val) hp e.le ≫ Pi.ι (fun w : S => (X.band w.val).B (-a w.val) (-o w.val)) v := by
    apply Pi.hom_ext; intro w
    rw [assoc,assoc,say_chimes,Data.inc_read,assoc]
    rcases eq_or_ne v w with rfl | ne
    · rw [Pi.ι_π_eq_id,comp_id]
    rw [Pi.ι_π_of_ne _ ne,comp_zero]
    exact Data.short_read _ _ _ _ (neg_le_neg
      (b.away (Subtype.coe_injective.ne ne.symm)).ge)
  have := (X.ses_read ho b e rfl).epi
  rw [← cancel_epi (X.read v.val (-o v.val) hp e.le),← assoc,← f,
    assoc,assoc,h]; simp

private lemma high_iso (l : o ≤ a) (z : ∀ w ∉ S, a w = o w) (ho : X.High o)
    {i j : S → ℝ} (ei : ∀ w, i w = -a w.val) (ej : ∀ w, j w = -o w.val) :
    IsIso (Pi.lift fun w : S => R.peek l w.val (ei w).le (ej w).le) := by
  have r : i = _ := funext ei; subst i
  have r : j = _ := funext ej; subst j
  have := R.high_epi (S := S) l ho
  have := R.high_mono l z ho
  exact isIso_of_mono_of_epi (R.chimes S l)

end high

end

variable [Infinite V]

theorem chimes_iso (l : o ≤ a) (z : ∀ w ∉ S, a w = o w) :
    IsIso (R.chimes S l) := by
  obtain ⟨w,h⟩ := (Set.toFinite S).exists_notMem
  obtain ⟨p,hp,u⟩ := X.raise o w
  let b := a + (p - o)
  have e (s) : b s = a s + (p s - o s) := by simp [b]
  have k : p ≤ b := by
    intro s; rw [e,← add_sub_assoc,le_sub_iff_add_le,add_comm (p s)]
    exact add_le_add_left (l s) _
  have v : a ≤ b := le_add_of_nonneg_right (sub_nonneg.mpr u.le)
  have po := R.far l k u.le v rfl (fun s => by
    rcases eq_or_ne s w with rfl|d
    · exact .inl (z _ h)
    exact .inr (u.away d).symm)
  have : IsIso (R.next l k u.le v) := by
    have := isIso_cokernel_map_of_isPushout po
    unfold next Fly.carry
    apply G.Γ.map_isIso
  have z' (s) (hs : s ∉ S) : b s = p s := by rw [e,z s hs,add_sub_cancel]
  have t (s : S) := u.away (show s.val ≠ w from fun e => h (e ▸ s.property))
  have i (s : S) : -a s.val = -b s.val := by rw [e,t,sub_self,add_zero]
  have j (s : S) : -o s.val = -p s.val := by rw [t]
  have := high_iso R k z' hp (i := fun s => -a s.val) (j := fun s => -o s.val) i j
  suffices R.chimes S l = R.next l k u.le v ≫
      Pi.lift fun s : S => R.peek k s.val (i s).le (j s).le by
    rw [this]; infer_instance
  apply Pi.hom_ext; intro s
  rw [chimes_π,Category.assoc,Pi.lift_comp_π,next_peek]

end Roof
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
