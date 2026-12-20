module
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.Slot.Rad

namespace OAI.NumberTheory.BSD

public theorem sharpAPI : SharpAPI where
  drop_mono := SlotProof.drop_mono
  drop_le := SlotProof.drop_le
  drop_eq_iff := SlotProof.drop_eq_iff
  red_zero_iff := SlotProof.red_zero_iff
  depth_iff := SlotProof.depth_iff
  sharp_of_drop := SlotProof.sharp_of_drop
  gain_sub_gain_ge := SlotProof.gain_sub_gain_ge
  sharp_pi := fun f v => SlotProof.sharp_pi f v
  depth_pi := fun f v => SlotProof.depth_pi f v
  red_other := SlotProof.red_other
  bijective_of_sharp := SlotProof.bijective_of_sharp
  integral_of_two := SlotProof.integral_of_two
  of_factor := SlotProof.of_factor
  tendsto_gain := SlotProof.tendsto_gain
  sharp_sub := SlotProof.sharp_sub
  sharp_quot := SlotProof.sharp_quot
  sharp_prod := SlotProof.sharp_prod
  depth_sub := SlotProof.depth_sub
  depth_quot := SlotProof.depth_quot
  depth_prod := SlotProof.depth_prod
  red_zero := SlotProof.red_zero
  drop_eq := SlotProof.drop_eq
  widen := SlotProof.widen
  bounds := SlotProof.bounds
  gain_sub_gain_bounds := SlotProof.gain_sub_gain_bounds
  gain_bounds := SlotProof.gain_bounds
  gain_eq := SlotProof.gain_eq
  comp := SlotProof.comp
  integral_lo := SlotProof.integral_lo
  integral_hi := SlotProof.integral_hi
  good_iff := SlotProof.good_iff
  len_eq := SlotProof.len_eq
  price_affine := SlotProof.price_affine
  mass_affine := SlotProof.mass_affine
  extend_cut := SlotProof.extend_cut
  extend_generic := SlotProof.extend_generic
  integral_of_approx := SlotProof.integral_of_approx

end OAI.NumberTheory.BSD
