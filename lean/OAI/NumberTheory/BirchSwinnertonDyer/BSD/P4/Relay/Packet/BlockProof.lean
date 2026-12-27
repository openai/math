module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Shear

/-!
# Paired blocks form a differential

Here we gather `BlockLaws`, using the expressions of the sheared
blocks as the hop differential transported to final coordinates
(plus standard pairing away from residual summands).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
noncomputable section
open CategoryTheory Preadditive Limits
open SharedCat P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]
variable (R : Packet C) {s : Scale} (f : R.FitsRange s)

section
include f

lemma residual_delta (t : Tag) (n : ℤ) :
    R.residual n ≫ (R.delta s).get t n = (R.delta s).get t n := by
  cases t <;> simp only [Blocks.get, Tag.dst]
  · rw [R.delta_a _ _ f, residual_fromOld_assoc]
  · rw [R.delta_b _ _ f, residual_fromOld_assoc]
  · rw [delta_c, residual_sq_assoc]
  · rw [delta_p, comp_sub, residual_sq_assoc, residual_sq]

lemma delta_residual (t : Tag) (n : ℤ) :
    (R.delta s).get t n ≫ R.residual (t.dst n) = (R.delta s).get t n := by
  cases t <;> simp only [Blocks.get, Tag.dst]
  · rw [R.delta_a _ _ f, Category.assoc, Category.assoc, toOld_residual]
  · rw [R.delta_b _ _ f, Category.assoc, Category.assoc, toNew_residual]
  · rw [delta_c, Category.assoc, Category.assoc, toNew_residual]
  · rw [delta_p, sub_comp, Category.assoc, Category.assoc, toOld_residual, residual_sq]

variable (n : ℤ)

lemma block_a :
    (R.blocks s).a n = R.fromOld s n ≫ R.hop s (n+1) ≫ R.toOld s (n+1) := by
  rw [blocks, Blocks.add_a, Blocks.basic_a, zero_add, R.delta_a _ _ f]

lemma block_b :
    (R.blocks s).b n = R.fromOld s n ≫ R.hop s (n+1) ≫ R.toNew s (n+1) := by
  rw [blocks, Blocks.add_b, Blocks.basic_b, zero_add, R.delta_b _ _ f]

omit f in
lemma block_c :
    (R.blocks s).c n = R.residual n ≫ R.hop s n ≫ R.toNew s n := by
  rw [blocks, Blocks.add_c, Blocks.basic_c, zero_add, delta_c]

omit f in
lemma block_p :
    (R.blocks s).p n = R.residual n ≫ R.hop s n ≫ R.toOld s n +
      (𝟙 _ - R.residual n) := by
  rw [blocks, Blocks.add_p, Blocks.basic_p, delta_p, add_sub_left_comm]

omit f in
lemma reunite {T : C} (x : R.lane (n+1) ⟶ T) :
    R.toOld s n ≫ R.fromOld s n ≫ x + R.toNew s n ≫ R.residual (n+1) ≫ x =
      R.latch s (n+1) ≫ x := by
  rw [← R.sheared_split, add_comp, Category.assoc, Category.assoc]

lemma chain_old :
    R.toOld s n ≫ (R.blocks s).a n + R.toNew s n ≫ (R.blocks s).p (n+1) =
      R.hop s (n+1) ≫ R.toOld s (n+1) := by
  rw [R.block_a f, block_p, comp_add, comp_sub, Category.comp_id, toNew_residual, sub_self,
    add_zero, reunite, R.latch_hop_assoc _ f]

lemma chain_new :
    R.toOld s n ≫ (R.blocks s).b n + R.toNew s n ≫ (R.blocks s).c (n+1) =
      R.hop s (n+1) ≫ R.toNew s (n+1) := by
  rw [R.block_b f, block_c, reunite, R.latch_hop_assoc _ f]

lemma chain_again {T : C} {o : R.lane n ⟶ T} {v : R.lane (n+1) ⟶ T} {z : R.lane (n+1+1) ⟶ T}
    (h : R.toOld s n ≫ o + R.toNew s n ≫ v = R.hop s (n+1) ≫ z) :
    R.hop s n ≫ R.toOld s n ≫ o + R.hop s n ≫ R.toNew s n ≫ v = 0 := by
  rw [← comp_add, h, R.hop_sq_assoc _ f, zero_comp]

lemma old_again {T : C} {o : R.lane (n+1) ⟶ T} {v : R.lane (n+1+1) ⟶ T}
    {z : R.lane (n+1+1+1) ⟶ T}
    (h : R.toOld s (n+1) ≫ o + R.toNew s (n+1) ≫ v = R.hop s (n+1+1) ≫ z) :
    (R.blocks s).a n ≫ o + (R.blocks s).b n ≫ v = 0 := by
  rw [R.block_a f, R.block_b f]
  simp only [Category.assoc]
  rw [← comp_add, R.chain_again f _ h, comp_zero]

lemma new_again {T : C} {o : R.lane n ⟶ T} {v : R.lane (n+1) ⟶ T} {z : R.lane (n+1+1) ⟶ T}
    (h : R.toOld s n ≫ o + R.toNew s n ≫ v = R.hop s (n+1) ≫ z)
    (ho : R.residual n ≫ o = o) :
    (R.blocks s).p n ≫ o + (R.blocks s).c n ≫ v = 0 := by
  rw [block_p, block_c, add_comp, sub_comp, Category.id_comp, ho, sub_self, add_zero]
  simp only [Category.assoc]
  rw [← comp_add, R.chain_again f _ h, comp_zero]

theorem blocks_isDiff : IsDiff (R.blocks s) where
  aa n := R.old_again f n (R.chain_old f _)
  ab n := R.old_again f n (R.chain_new f _)
  pa n := R.new_again f n (R.chain_old f _) (by rw [R.block_a f, residual_fromOld_assoc])
  pb n := R.new_again f n (R.chain_new f _) (by rw [R.block_b f, residual_fromOld_assoc])

end

section
variable (s)
variable {i n : ℤ} (h : i+1 = n) (S : BinSum (R.lane i) (R.lane n))

def q' : R.lane n ⟶ S.pt :=
  S.lift ((Recipe.qOld' s _ _ h).eval R) ((Recipe.qNew' s _ _ h).eval R)

def sec' : S.pt ⟶ R.lane n :=
  S.desc ((Recipe.iOld' s _ _ h).eval R) (R.residual n)

def both' : S.pt ⟶ S.pt := S.map S (R.residual i) (R.residual n)

lemma q'_eq (S : BinSum (R.lane i) (R.lane (i+1))) :
    R.q' s rfl S = S.lift (R.toOld s i) (R.toNew s i) := rfl

lemma sec'_eq (S : BinSum (R.lane i) (R.lane (i+1))) :
    R.sec' s rfl S = S.desc (R.fromOld s i) (R.residual (i+1)) := rfl

lemma q_both' :
    R.q' s h S ≫ R.both' S = R.q' s h S := by
  subst n
  rw [q'_eq, both', BinSum.lift_map, toOld_residual, toNew_residual]

lemma both_sec' :
    R.both' S ≫ R.sec' s h S = R.sec' s h S := by
  subst n
  rw [sec'_eq, both', BinSum.map_desc, residual_fromOld, residual_sq]

lemma sec_q' :
    R.sec' s h S ≫ R.q' s h S = R.both' S := by
  subst n
  rw [sec'_eq, q'_eq, both']
  apply S.hom_ext'
  · rw [BinSum.inl_desc_assoc, BinSum.comp_lift, fromOld_toOld, fromOld_toNew,
      BinSum.lift_left, BinSum.inl_map]
  · rw [BinSum.inr_desc_assoc, BinSum.comp_lift, residual_toOld, residual_toNew,
      BinSum.lift_right, BinSum.inr_map]

lemma q_sec' :
    R.q' s h S ≫ R.sec' s h S = R.latch s n := by
  subst n
  rw [sec'_eq, q'_eq, BinSum.lift_desc, sheared_split]


variable {s}
include f

lemma q_chain' {j} (e : n = j) (T : BinSum (R.lane j) (R.lane (n+1))) :
    R.up n ≫ R.q' s (by rw [← e]) T = R.q' s h S ≫ (R.blocks s).block' h e rfl S T := by
  subst j n
  rw [q'_eq, q'_eq, Blocks.block'_rfl, Blocks.block, BinSum.comp_lift, BinSum.lift_mat,
    R.chain_old f, R.chain_new f, hop, Category.assoc, Category.assoc, latch_toOld, latch_toNew]

end

section
variable (s)

lemma pre_one : R.pre 1 = R.unit (initial 1) :=
  R.split.zip_zero _

lemma residual_one : R.residual 1 = R.unit (initial 1) := by
  change R.residual (0+1) = R.unit (initial (0+1))
  rw [residual_next, R.down_zero 0 le_rfl, zero_comp, comp_zero, sub_zero, zero_add, pre_one]

lemma fromOld_zero : R.fromOld s 0 = 0 := R.fan_src_zero le_rfl _

lemma toOld_zero : R.toOld s 0 = 0 := R.fan_dst_zero le_rfl _

lemma toNew_zero : R.toNew s 0 = R.unit (initial (0+1)) := by
  calc
    _ = R.unit (initial (0+1)) ≫ R.toNew s 0 := (Fan.unit_eval ..).symm
    _ = _ := by
      have e : R.residual (0+1) = R.unit (initial (0+1)) := R.residual_one
      rw [← e, residual_toNew]

lemma q_one' (S : BinSum (R.lane 0) (R.lane (0+1))) :
    R.q' s rfl S = R.unit (initial (0+1)) ≫ S.inr := by
  rw [q'_eq, toOld_zero, toNew_zero, BinSum.lift_right]

lemma sec_one' (S : BinSum (R.lane 0) (R.lane (0+1))) :
    R.sec' s rfl S = S.snd ≫ R.unit (initial (0+1)) := by
  have e : R.residual (0+1) = R.unit (initial (0+1)) := R.residual_one
  rw [sec'_eq, fromOld_zero, e, BinSum.desc_right]

end

include f

public theorem blockLaws_impl : R.BlockLaws s where
  isDiff := R.blocks_isDiff f
  residual_sq := R.residual_sq
  residual_delta := R.residual_delta f
  delta_residual := R.delta_residual f
  ins_latch := R.ins_latch f
  latch_universal := R.latch_universal f
  q_both S n := R.q_both' s (sub_add_cancel ..) (S n)
  both_sec S n := R.both_sec' s (sub_add_cancel ..) (S n)
  sec_q S n := R.sec_q' s (sub_add_cancel ..) (S n)
  q_sec S n := R.q_sec' s (sub_add_cancel ..) (S n)
  q_chain S n hn := by
    rw [← R.up_of n hn]
    exact R.q_chain' f (sub_add_cancel ..) (S n) (add_sub_cancel_right n 1).symm (S (n+1))
  residual_one := R.residual_one
  q_one S := R.q_one' s (S 1)
  sec_one S := R.sec_one' s (S 1)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
