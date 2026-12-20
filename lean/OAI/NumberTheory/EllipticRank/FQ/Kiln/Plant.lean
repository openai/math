module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.GradeRed
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Mute
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Cash
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Compile
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Drop
public import OAI.NumberTheory.EllipticRank.FQ.Plant

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

abbrev mill (z : Input) : Mill z where
  toQGauge := gauge z
  δ_eq := rfl
  lip_eq := rfl
  idc := idc
  browse := browse z
  legal_browse := legal_browse z
  enum_all := enum_all
  vol_bound := vol_bound
  ingot := ingot
  legal_ingot := legal_ingot z
  proj_ingot h := proj_ingot h
  prod_ingot h k := prod_ingot h k
  dim_ingot := dim_ingot
  ht_ingot := ht_ingot
  fee_ingot h _ f := fee_ingot h f
  cash h _ _ a U := cash h a U

abbrev plant (z : Input) : Plant z where
  toMill := mill z
  clear_prod h k := clear_prod h k
  mute := mute
  legal_mute := legal_mute
  mute_le := mute_le
  mute_price := mute_price
  mute_zero := mute_zero
  mute_add := mute_add
  mute_stereo := mute_stereo
  mute_wait := mute_wait
  mute_tap := mute_tap
  mute_split := mute_split

open ChuteProof in
def chute {z : Input} (r : Zoom z) : Chute r (mill z) (mill r.high) where
  drop := drop r
  legal_drop := legal_drop r
  dim_drop := dim_drop r
  ht_drop := ht_drop r
  onto := onto r
  drop_image := drop_image r
  drop_ker := drop_ker r
  drop_prod := drop_prod r
  drop_ingot := drop_ingot r
  drop_bot := drop_bot r
  drop_sup := drop_sup r
  drop_inf := drop_inf r
  drop_pi := drop_pi r
