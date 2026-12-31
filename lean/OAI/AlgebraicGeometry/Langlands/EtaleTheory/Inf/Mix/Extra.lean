module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

/-!
# Horizontal contraction of the mixed forms

Substitute vertex variables, possibly evaluating them at actual inputs. This
is *not* a morphism on relative forms in the usual sense: evaluated variables
no longer belong to the constant ring. Instead specify a derivation taking all
variables to zero independently of their evaluations.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A) {I J : Type} (g : I → Option J)

open Env

local notation "P" => tube d x I
local notation "Q" => tube d x J

def repl (d : ℕ) {J : Type} : Option J → A → T d A J
  | none => const d (.id A) J
  | some j => var d (.id A) J j

lemma eval_repl (j : Option J) (a : A) : eval d (.id A) J (repl d j a) = a := by
  cases j
  · exact eval_c ..
  · exact eval_v ..

def deriv : (P).T →+* (Q).First :=
  lift 0 (d+1) (.id A) I ((Q).jet.comp (const d (.id A) J))
    (fun i a ↦ Dual.base (repl d (g i) a))
    ((eval d (.id A) J).comp Dual.fst) (.id A) (map_zero _)
    (fun _ ↦ eval_c ..) (fun _ _ ↦ eval_repl ..)
    ((Q).first_nil rfl (eval_nil ..))

lemma deriv_c (a) : deriv d x g (const d (.id A) I a) =
    (Q).jet (const d (.id A) J a) := by
  erw [deriv,lift_c]
  rfl

lemma deriv_v (i a) : deriv d x g (var d (.id A) I i a) =
    Dual.base (repl d (g i) a) := by erw [deriv,lift_v]

lemma eval_deriv :
    (eval d (.id A) J).comp (Dual.fst.comp (deriv d x g)) =
      eval d (.id A) I := by
  refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · rw [RingHom.comp_apply,RingHom.comp_apply,deriv_c,eval_c]
    exact eval_c ..
  · rw [RingHom.comp_apply,RingHom.comp_apply,deriv_v,Dual.fst_base,eval_repl,eval_v]

lemma deriv_zero (b) : Dual.snd (deriv d x g (f d x I b)) = 0 := by
  induction b using Env.induction with
  | cst a =>
    rw [f_c,deriv_c,← f_c]
    erw [(Q).jet_const (const d x J a),Dual.snd_base]
  | atom => rw [f_v,deriv_v,Dual.snd_base]
  | add _ _ i j => rw [map_add,map_add,map_add,i,j,zero_add]
  | mul _ _ i j => rw [map_mul,map_mul,Dual.snd_mul,i,j,smul_zero,smul_zero,zero_add]

def reset : Basin.Tangent (P) (Q) where
  u := Dual.fst.comp (deriv d x g)
  d := ((Q).bit 1).subtype.toAddMonoidHom.comp (Dual.snd.comp (deriv d x g).toAddMonoidHom)
  bound := le_rfl
  ideal {a} h := (DFunLike.congr_fun (eval_deriv d x g) a).trans h
  d_bit a := (Dual.snd (deriv d x g a)).property
  zero b := congrArg Subtype.val (deriv_zero d x g b)
  deriv a b := by
    change (Dual.snd (deriv d x g (a*b))).val = _
    rw [map_mul,Dual.snd_mul]
    rfl

lemma reset_c (a) :
    (reset d x g).map (c d x I a) = c d x J a := by
  rw [c,RingHom.comp_apply,Basin.Tangent.map_c]
  change (Q).c (Dual.fst (deriv d x g _)) = _
  rw [deriv_c]
  rfl

lemma reset_D (a) :
    (reset d x g).map (D d x I a) = D d x J a := by
  change (reset d x g).map ((P).slope ((P).c _)) = _
  rw [Basin.Tangent.map_D]
  change (Dual.snd (deriv d x g _)).val = _
  rw [deriv_c]
  rfl

lemma reset_atom (i a) :
    (reset d x g).map (atom d x I i a) =
      (g i).elim (c d x J a) (fun j ↦ atom d x J j a) := by
  rw [atom,Basin.Tangent.map_c]
  change (Q).c (Dual.fst (deriv d x g _)) = _
  rw [deriv_v,Dual.fst_base]
  cases g i <;> rfl

lemma reset_face (k : J → I) (h : ∀ j, g (k j) = some j) :
    (reset d x g).map.comp (face d x k).map = .id _ := by
  apply RingHom.ext
  apply Mix.ext
  · intro; rw [RingHom.comp_apply,face,move_c,reset_c]; rfl
  · intro; rw [RingHom.comp_apply,face,move_D,reset_D]; rfl
  · intro _ _; rw [RingHom.comp_apply,face,move_atom,reset_atom,h]; rfl

lemma reset_naturality {I' J' : Type} (g' : I' → Option J')
    (k : I → I') (l : J → J') (h : ∀ i, g' (k i) = (g i).map l) :
    (reset d x g').map.comp (face d x k).map =
      (face d x l).map.comp (reset d x g).map := by
  unfold face
  apply RingHom.ext
  apply Mix.ext
  · intro; rw [RingHom.comp_apply,RingHom.comp_apply,move_c,reset_c,reset_c,move_c]
  · intro; rw [RingHom.comp_apply,RingHom.comp_apply,move_D,reset_D,reset_D,move_D]
  · intro i a
    rw [RingHom.comp_apply,RingHom.comp_apply,move_atom,reset_atom,h,reset_atom]
    cases g i
    · exact (move_c ..).symm
    · exact (move_atom ..).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix
