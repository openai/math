module

public import OAI.NumberTheory.Langlands.BlochKato.Tone
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import Mathlib.GroupTheory.QuotientGroup.Defs
import OAI.NumberTheory.Langlands.ALab.Flag

/-!
# Tones from additive readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab

namespace Tone

/-- Nonnegative ultrametric compatible with translations of an additive register.
Allows off-diagonal zeros. -/
structure Chime (Y : ALab finiteKit) (t : Tone Y.lab) : Prop where
  nonneg : 0 ≤ t
  self (a : Y) : t a a = 0
  symm (a b : Y) : t a b = t b a
  tri (a b c : Y) : t a c ≤ max (t a b) (t b c)
  trans (a b u : Y) : t (a+u) (b+u) = t a b

namespace Chime

variable {Y Z : ALab finiteKit} {t v : Tone Y.lab}

lemma pull (h : Chime Y t) (f : Z →+ Y) : Chime Z (pull f t) where
  nonneg _ _ := h.nonneg _ _
  self _ := h.self _
  symm _ _ := h.symm ..
  tri _ _ _ := h.tri ..
  trans a b u := by
    change t (f (a+u)) (f (b+u)) = _
    rw [map_add,map_add]
    exact h.trans ..


lemma zero : Chime Y 0 :=
  ⟨le_rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => le_max_left .., fun _ _ _ => rfl⟩

lemma sup (h : Chime Y t) (k : Chime Y v) : Chime Y (t ⊔ v) where
  nonneg := h.nonneg.trans le_sup_left
  self _ := by simp [h.self,k.self]
  symm a b := congrArg₂ (· ⊔ ·) (h.symm a b) (k.symm a b)
  tri a b c :=
    sup_le ((h.tri a b c).trans (max_le_max le_sup_left le_sup_left))
      ((k.tri a b c).trans (max_le_max le_sup_right le_sup_right))
  trans a b u := congrArg₂ (· ⊔ ·) (h.trans a b u) (k.trans a b u)

lemma full {c} (hc : 0 ≤ c) : Chime Y (full _ c) where
  nonneg _ _ := by simp [Tone.full]; split <;> first | exact hc | exact le_rfl
  self _ := by simp [Tone.full]
  symm a b := by unfold Tone.full; split <;> split <;> grind
  tri a b d := by
    by_cases h : a = b
    · subst a; exact le_max_right ..
    apply le_max_of_le_left
    unfold Tone.full
    rw [ite_eq_right h]
    split; exact hc; exact le_rfl
  trans a b u := by
    classical
    unfold Tone.full
    exact if_congr (show a+u = b+u ↔ a = b by simp) rfl rfl

lemma single (f : Y →+ Z) {c} (hc : 0 ≤ c) : Chime Y (single f c) :=
  (full (Y:=Z) hc).pull f

lemma trans_zero (h : Chime Y t) (a b : Y) : t (a-b) 0 = t a b := by
  simpa [sub_eq_add_neg] using h.trans a b (-b)

/-- Assemble from quotient and restriction. -/
private lemma lift {K : ALab finiteKit} (h : Chime Y t) (f : ALab.Flag K Y Z)
    (c : ℝ) (hi : ∀ a b, t a b ≤ c) (lo : ∀ a b : Y, f.p a ≠ f.p b → t a b = c)
    (g : Good (Tone.pull (A := K.lab) f.i t)) : Good t := by
  suffices Tone.pull f.coord ((Tone.full _ c).product (Tone.pull f.i t)) = t from
    this ▸ ((good_full _ c).product g).pull _
  funext a b
  obtain ⟨⟨x,u⟩,rfl⟩ := f.coord.symm.surjective a
  obtain ⟨⟨y,v⟩,rfl⟩ := f.coord.symm.surjective b
  unfold Tone.pull
  rw [Gate.apply_symm_apply,Gate.apply_symm_apply]
  simp only [product,Tone.full]
  split
  · subst y
    rw [f.coord_symm_apply,f.coord_symm_apply]
    rw [show f.σ x + f.i u = f.i u + f.σ x from add_comm ..,
      show f.σ x + f.i v = f.i v + f.σ x from add_comm ..]
    exact (h.trans ..).symm
  · rename_i ne
    rw [lo (f.coord.symm _) (f.coord.symm _) (by simpa [f.coord_symm_apply] using ne)]
    split; rfl; exact max_eq_left (hi ..)

lemma good (h : Chime Y t) : Good t := by
  suffices ∀ n (Y : ALab finiteKit) (_ : Fintype Y) (t),
      Chime Y t → Fintype.card Y = n → Good t from
    this _ Y (Fintype.ofFinite _) t h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ t h en
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a : Y => t a 0)
      Finset.univ_nonempty
    let c := t a 0
    have hi (x y : Y) : t x y ≤ c := (h.trans_zero ..).symm.trans_le (ha _ (Finset.mem_univ _))
    by_cases h0 : c ≤ 0
    · have et : t = 0 := le_antisymm (fun _ _ => (hi ..).trans h0) h.nonneg
      rw [et]; exact good_zero
    let N : AddSubgroup Y :=
      { carrier := {x | t x 0 < c}
        zero_mem' := (h.self _).trans_lt (lt_of_not_ge h0)
        add_mem' := fun {x y} hx hy => by
          refine (h.tri (x+y) y 0).trans_lt (max_lt ?_ hy)
          have hh := h.trans x 0 y
          rw [zero_add] at hh; exact hh.trans_lt hx
        neg_mem' := fun {x} hx => by
          show t (-x) 0 < c
          rw [← zero_sub, h.trans_zero, h.symm]; exact hx }
    let K := ALab.ofFinite N
    let : Finite (Y ⧸ N) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective N)
    let Z := ALab.ofFinite (Y ⧸ N)
    let f : K.Flag Y Z :=
      { i := ⟨N.subtype,trivial⟩
        p := ⟨QuotientAddGroup.mk' N,trivial⟩
        σ := ⟨Quotient.out,trivial⟩
        injective := Subtype.val_injective
        exact' := fun x => (QuotientAddGroup.eq_zero_iff x).trans
          ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.2⟩
        sec := Quotient.out_eq }
    apply h.lift f c hi
    · intro x y ne
      refine le_antisymm (hi ..) (not_lt.mp fun lt => ne ?_)
      exact (QuotientAddGroup.eq_iff_sub_mem (N := N)).mpr ((h.trans_zero ..).trans_lt lt)
    · let := Fintype.ofFinite K
      have hk : Fintype.card K < n := by
        rw [← en]
        refine Fintype.card_lt_of_injective_not_surjective f.i f.injective fun hs => ?_
        obtain ⟨x,hx⟩ := hs a
        exact lt_irrefl c (show t a 0 < c from hx ▸ x.2)
      exact ih _ hk K _ _ (h.pull f.i.addHom) rfl

lemma sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Tone Y.lab}
    (h : ∀ i ∈ s, Chime Y (f i)) :
    Chime Y (s.sup' hs f) :=
  Finset.sup'_induction hs f (fun _ h _ => sup h) h

end Chime
end Tone
end OAI.NumberTheory.Langlands.BlochKato
