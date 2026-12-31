module

public import OAI.NumberTheory.Langlands.AG.K0.Index
import Mathlib.Tactic.Abel

/-!
# Relative volumes in K₀: proofs
-/

open CategoryTheory Limits CategoryTheory.Category

namespace OAI.NumberTheory.Langlands.AG.K0

universe v u

namespace Serre

variable {C : Type u} [Category.{v} C] [Abelian C] {P : C → Prop} (hp : Serre P)
variable {A X Y Z : C} {f : X ⟶ A} {g : Y ⟶ A} {k : Z ⟶ A}

include hp

lemma ker (h : Commens P f g) : P (kernel f) :=
  (hp.kernel_pullback_iff (IsPullback.of_hasPullback f g).flip).mp h.snd.ker

lemma ker' (h : Commens P f g) : P (kernel g) :=
  (hp.kernel_pullback_iff (IsPullback.of_hasPullback f g)).mp h.fst.ker

lemma common {r : Z ⟶ X} {s : Z ⟶ Y}
    (hf : P (kernel f)) (hg : P (kernel g)) (hr : IsSmall P r) (hs : IsSmall P s)
    (w : r ≫ f = s ≫ g) :
    Commens P f g ∧ vol P f g = index P r - index P s := by
  let t := pullback.lift r s w
  have er : t ≫ pullback.fst f g = r := pullback.lift_fst ..
  have es : t ≫ pullback.snd f g = s := pullback.lift_snd ..
  rw [← er] at hr ⊢
  rw [← es] at hs ⊢
  have pb := IsPullback.of_hasPullback f g
  have h : Commens P f g :=
    ⟨⟨(hp.kernel_pullback_iff pb).mpr hg, hp.cokernel_right hr.coker⟩,
     ⟨(hp.kernel_pullback_iff pb.flip).mpr hf, hp.cokernel_right hs.coker⟩⟩
  have ht := hp.small_left hr h.fst.ker
  exact ⟨h, by rw [vol_eq, hp.index_comp ht h.fst, hp.index_comp ht h.snd, add_sub_add_left_eq_sub]⟩

lemma symm (h : Commens P f g) : Commens P g f :=
  (hp.common (hp.ker' h) (hp.ker h) h.snd h.fst pullback.condition.symm).1

lemma trans (h : Commens P f g) (h' : Commens P g k) :
    Commens P f k ∧ vol P f g + vol P g k = vol P f k := by
  have pb := IsPullback.of_hasPullback (pullback.snd f g) (pullback.fst g k)
  have hr := hp.small_pullback pb h'.fst
  have hs := hp.small_pullback pb.flip h.snd
  have t := hp.common (hp.ker h) (hp.ker' h') (hp.small_comp hr h.fst)
    (hp.small_comp hs h'.snd)
    (by rw [assoc, pullback.condition, ← assoc, pb.w, assoc, pullback.condition, assoc])
  refine ⟨t.1, ?_⟩
  have e := congrArg (index P) pb.w
  rw [hp.index_comp hr h.snd, hp.index_comp hs h'.fst] at e
  rw [t.2, vol_eq, vol_eq, hp.index_comp hr h.fst, hp.index_comp hs h'.snd,
    eq_sub_iff_add_eq.mpr e]
  abel

public lemma volumeLaws : VolumeLaws P where
  serre := hp
  small_comp := hp.small_comp
  index_comp := hp.index_comp
  index_mem := hp.index_mem
  ker := hp.ker
  symm := hp.symm
  common := hp.common
  trans h h' := (hp.trans h h').1
  vol_trans h h' := (hp.trans h h').2
  kernel_comp := hp.kernel_comp
  biprod h h' := by
    have t := hp.common (hp.kernel_biprod (hp.ker h) (hp.ker h'))
      (hp.kernel_biprod (hp.ker' h) (hp.ker' h'))
      (hp.small_biprod h.fst h'.fst) (hp.small_biprod h.snd h'.snd)
      (by ext <;> simp [pullback.condition])
    refine ⟨t.1, ?_⟩
    rw [t.2, hp.index_biprod h.fst h'.fst, hp.index_biprod h.snd h'.snd, vol_eq, vol_eq]
    abel

end Serre

public theorem volumeAPI : VolumeAPI.{v,u} := fun hp ↦ hp.volumeLaws

end OAI.NumberTheory.Langlands.AG.K0
