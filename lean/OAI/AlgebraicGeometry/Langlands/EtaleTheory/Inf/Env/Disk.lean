module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Envelope
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Dual
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin.Euler

/-!
# Poincaré lemma for the thick disk
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

namespace Env
variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A) (I : Type)

/-- Envelope, modulus zero and positive order. -/
abbrev shell := Env 0 (d+1) x I
abbrev const := c 0 (d+1) x I
abbrev var := v 0 (d+1) x I

def eval : shell d x I →+* A :=
  (Red.lift 0 x (.id _) (map_zero x)).comp (red 0 d x I)

lemma eval_c (a) : eval d x I (const d x I a) = x a := by
  rw [eval,RingHom.comp_apply,red_c]
  rfl

lemma eval_v (i a) : eval d x I (var d x I i a) = a := by
  rw [eval,RingHom.comp_apply,red_v]
  rfl

lemma mk_eval (z) : Red.mk 0 x (eval d x I z) = red 0 d x I z := by
  rw [eval,RingHom.comp_apply]
  obtain ⟨a,e⟩ := Red.surj 0 x (red 0 d x I z)
  rw [← e]
  rfl

lemma eval_surj [Nonempty I] : Function.Surjective (eval d x I) :=
  fun a ↦ ⟨_,eval_v _ _ _ Classical.ofNonempty a⟩

lemma eval_nil : RingHom.ker (eval d x I) ^ (d+1) = ⊥ := by
  refine bot_unique ((Ideal.pow_right_mono ?_ _).trans (nil 0 d x I).le)
  intro z h
  rw [RingHom.mem_ker] at h ⊢
  rw [← mk_eval,h,map_zero]

@[elab_as_elim]
lemma induction {P : shell d x I → Prop} (z)
    (cst : ∀ a, P (const d x I a))
    (atom : ∀ i a, P (var d x I i a))
    (add : ∀ z w, P z → P w → P (z+w))
    (mul : ∀ z w, P z → P w → P (z*w)) :
    P z := by
  obtain ⟨p,rfl⟩ := surj _ _ _ _ z
  induction p using MvPolynomial.induction_on with
  | C => exact cst _
  | add _ _ h g => rw [map_add]; exact add _ _ h g
  | mul_X _ _ h => rw [map_mul]; exact mul _ _ h (atom ..)

@[instance_reducible] def disk : Basin where
  n := d+1
  B := R
  T := shell d x I
  f := const d x I
  I := RingHom.ker (eval d x I)

variable (h : Function.Surjective x)
  (hn : RingHom.ker x ^ (d+1) = ⊥)

include h hn in
lemma const_inj : Function.Injective (const d x I) :=
  Function.LeftInverse.injective (lift_c 0 (d+1) x I (.id _)
    (fun _ a ↦ (h a).choose) x (.id _) rfl (fun _ ↦ rfl)
    (fun _ a ↦ (h a).choose_spec) hn)

/-- Coordinate relative to an origin. -/
def offset (i : I) (a : A) : (disk d x I).I :=
  ⟨var d x I i a - const d x I (h a).choose,by
    show eval d x I _ = 0
    rw [map_sub,eval_v,eval_c,(h a).choose_spec,sub_self]⟩

local notation "T" => shell d x I
local notation "J" => Basin.I (disk d x I)

def scale : T →+* Dual T J :=
  lift 0 (d+1) x I (Dual.base.comp (const d x I))
    (fun i a ↦ Dual.mk (var d x I i a) (offset d x I h i a))
    ((eval d x I).comp Dual.fst) (.id _) (map_zero _)
    (fun a ↦ eval_c d x I a) (fun i a ↦ eval_v d x I i a)
    (Dual.nil J d (eval_nil ..) (fun a ha e ↦ Subtype.ext (by
      have g := Ideal.mul_mem_mul ha e.property
      change a * e.val ∈ J^d * J at g
      rw [← pow_succ,show J^(d+1) = ⊥ from eval_nil ..] at g
      exact g)))

local notation "E" => scale d x I h
lemma scale_c (a) : E (const d x I a) = Dual.base (const d x I a) := by
  erw [scale,lift_c]
  rfl

lemma scale_v (i a) :
    E (var d x I i a) = Dual.mk (var d x I i a) (offset d x I h i a) := by
  erw [scale,lift_v]

lemma scale_fst : Dual.fst.comp E = .id _ := by
  refine ext (fun a ↦ ?_) (fun i a ↦ ?_)
  · rw [RingHom.comp_apply,scale_c]; rfl
  · rw [RingHom.comp_apply,scale_v]; rfl

local notation "P" => disk d x I

def euler : (P).Euler where
  v := ((J).subtype.toAddMonoidHom.comp Dual.snd).comp (E).toAddMonoidHom
  prod a b := by
    have e (z) : Dual.fst (E z) = z := DFunLike.congr_fun (scale_fst d x I h) z
    change (Dual.snd (E (a*b))).val = _
    rw [map_mul,Dual.snd_mul,e,e]
    rfl
  const b := by
    change (Dual.snd (E (const d x I b))).val = 0
    rw [scale_c]
    rfl
  ideal a := (Dual.snd (E a)).property

lemma offset_eigen (i a) :
    (euler d x I h).v (offset d x I h i a) = offset d x I h i a := by
  change (Dual.snd (E (var d x I i a - const d x I (h a).choose))).val = _
  rw [map_sub,scale_v,scale_c,map_sub,Dual.snd_base,sub_zero,Dual.snd_mk]

include h hn in
lemma disk_poincare (rat : ∀ n : ℕ, 0 < n → IsUnit (n : R)) :
    (P).Poincare := by
  refine (euler d x I h).poincare ?_
    ((P).c_injective (eval_nil ..) |>.comp (const_inj d x I h hn)) rat
  intro z
  induction z using Env.induction with
  | cst => exact .base (Nat.lt_irrefl _) _
  | atom i a =>
    have e : var d x I i a =
        const d x I (h a).choose + (offset d x I h i a).val := (add_sub_cancel ..).symm
    rw [e,map_add]
    refine .add (.base (Nat.lt_irrefl _) _) (.pos 1 (by omega) ?_)
    rw [Basin.Euler.lie_c,offset_eigen,one_smul]
  | add _ _ i j => rw [map_add]; exact i.add j
  | mul _ _ i j => rw [map_mul]; exact i.mul j Or.inl

end Env
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
