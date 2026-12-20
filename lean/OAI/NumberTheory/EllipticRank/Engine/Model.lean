module
public import OAI.NumberTheory.EllipticRank.Engine.Maps
public import OAI.NumberTheory.EllipticRank.Engine.Product
public import OAI.NumberTheory.EllipticRank.Engine.Stack
public import OAI.NumberTheory.RankCircuits.HX.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- The HX associated to any motor. -/
def model (H : Motor b K) : HX G K where
  Pin := H.Point
  Zone := H.Band
  repr o U := U.pts o
  length := Band.dim
  act := H.act
  act_add := act_add
  act_id := act_id
  act_comp := act_comp
  act_add_map := act_add_map
  ext := Band.ext
  length_mono U V h := (U.detect V ⊤ h).1
  detect o U V h := (U.detect V o h).2.2

  botZone := Band.bottom H
  imageZone := Band.image
  cutZone := Band.cut
  prodZone := Band.prod
  repr_bot := Band.pts_bottom H
  repr_image U f := U.pts_image f
  repr_cut U f := U.pts_cut f
  repr_prod U V := U.pts_prod V
  rank_length := Band.rank_length

  pinSpace _ := pointSpace
  zoneSpace := Card.space.witness
  legal_zero _ := Point.legal_zero
  legal_add _ := Point.legal_add
  legal_act _ := Motor.legal_act
  legal_length := Band.legal_dim
  legal_botZone := Band.legal_bottom
  legal_imageZone := Band.legal_image
  legal_cutZone := Band.legal_cut
  legal_prodZone := Band.legal_prod
  lift_image := Band.lift_image

  tuple := Point.tuple
  piZone := Band.pi
  legal_tuple _ := Point.legal_tuple
  legal_piZone := Band.legal_pi
  tuple_eval := Point.tuple_eval
  tuple_ext := Point.tuple_ext
  repr_pi := Band.pts_pi
