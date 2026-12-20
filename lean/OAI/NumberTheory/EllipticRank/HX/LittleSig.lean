module
public import OAI.NumberTheory.EllipticRank.HX.LittleOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Scale

abbrev knobs (G : Scale) : Knobs where
  Wire := Wire G
  Arr := Arr
  ar := G.Small
  prodCore := prod
  idCore := id
  compCore := MatZ.comp
  pairCore := pair
  fstCore := fst
  sndCore := snd
  inlCore := inl
  inrCore := inr
  piCore := pi
  tupleCore := tuple
  evalCore := eval
  diagCore := diag
  singleCore := single
  subtotalCore := subtotal

local instance {I : NSA.Obj.{0}} [(knobs G).Ar I] : G.Small I :=
  Knobs.Ar.size (K := knobs G)

instance : (knobs G).Coherent where
  legal_zero := show Legal (fun A B : Wire G => (0 : Arr A B)) by legal
  legal_hadd := show Legal (fun A B : Wire G => fun f g : Arr A B => f+g) by legal
  legal_neg := show Legal (fun A B : Wire G => fun f : Arr A B => -f) by legal
  legal_hsub := show Legal (fun A B : Wire G => fun f g : Arr A B => f-g) by legal
  legal_comp := show Legal (fun A B D : Wire G =>
      fun (g : Arr B D) (f : Arr A B) => g.comp f) by legal
  legal_prod := legal_prod
  legal_id := legal_id
  legal_pair := legal_pair
  legal_fst := legal_fst
  legal_snd := legal_snd
  legal_inl := legal_inl
  legal_inr := legal_inr
  legal_pi := show Legal (fun I [(knobs G).Ar I] => @pi G I) by legal
  legal_eval := show Legal (fun I [(knobs G).Ar I] => @eval G I) by legal
  legal_diag := show Legal (fun I [(knobs G).Ar I] => @diag G I) by legal
  legal_single := show Legal (fun I [(knobs G).Ar I] => @single G I) by legal
  legal_subtotal := show Legal (fun I [(knobs G).Ar I] => @subtotal G I) by legal
  legal_tuple := show Legal (fun A I [(knobs G).Ar I] => @tuple G I A) by legal
  fst_pair f g := fst_pair f g
  snd_pair f g := snd_pair f g
  fst_inl A B := fst_pair (id A) 0
  fst_inr A B := fst_pair 0 (id B)
  snd_inl A B := snd_pair (id A) 0
  snd_inr A B := snd_pair 0 (id B)
  sum_id A B := sum_id A B
  eval_tuple h k := eval_tuple h k
  eval_diag A i := eval_tuple (i := i) (W := fun _ => A) (f := fun _ => id A) (by legal) (by legal)
  subtotal_empty := subtotal_empty
  subtotal_plus A _ _ h := subtotal_plus A h
  eval_single_self h := eval_single_self h _
  eval_single_of_ne h hw := eval_single_ne hw h
  codiag_single A i := codiag_single A i
  comp_codiag f := comp_codiag f

/-- HX signature with Little wires: indices as wires and integer matrices as arrows. -/
abbrev sig (G : Scale) : Sig G where
  toKnobs := knobs G
  arity := ⟨by assumption⟩

end Little
end OAI.NumberTheory.RankCircuits.HX
