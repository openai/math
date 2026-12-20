module

public import OAI.NumberTheory.BSD.C05.Initial.Fuse
import OAI.NumberTheory.BSD.C05.Var.Action
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# The local pair

One color, axes y,z. Two record outcomes for the wall with column
e_y + e_z: image of the wall operator (negative), positive face.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C05.Initial

open HeckeWeil.AR ShaFiniteness Stage Obj Term MRP

variable {M : MarkAlg} {C : Stage}

private theorem surj [C.Full] {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.LExact g) (e : X.vol + Z.vol = Y.vol) :
    Function.Surjective g := by
  have h' : len g.range + len g.ker = Y.vol := by simpa using g.rank ⊤
  have k : len g.ker = X.vol := by
    rw [← show f.range = g.ker from h.2]
    simpa using Hom.len_map_of_injective h.1 ⊤
  apply Hom.range_eq_top.mp
  refine eq_of_len_eq le_top ?_
  rw [k, ← e, add_comm X.vol] at h'
  exact add_right_cancel h'

variable [C.Tensor] {k : C.Scalars Kalg} (W : DSys M C k)

section

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

theorem vol_vx (f : DFace ι) (A : DWidth ι) :
    ((W.d ι).obj (vx f A)).vol = f.cap A :=
  W.vol _ ⟨f,trivial⟩ A

private def seat (f : DFace ι) : {_f : DFace ι // True} := ⟨f,trivial⟩

private theorem ground_op (A : DWidth ι) (p : DWallPos ι) :
    groundAct W.d (vx ⊥ (A - p.weight)) (vx ⊥ A) (.ofWalls p) =
    ((W.d ι).op (seat ⊥) (.ofWalls p)).run _ _ := by
  rw [Rep.op_run (h := by rw [FLbl.deg_ofWalls, sub_add_cancel])]
  exact groundAct_of_edge ..

private theorem ground_res (A : DWidth ι) (f : DFace ι) :
    groundAct W.d (vx ⊥ A) (vx f A) (.ofWalls 0) =
    (W.d ι).res (show seat ⊥ ≤ seat f from (show (⊥ : DFace ι) ≤ f from bot_le)) A :=
  groundAct_of_edge ..

theorem image_range (z : ℝ) (p : DWallPos ι) :
    image W z p = ((W.d ι).op ⟨⊥, trivial⟩ (.ofWalls p)).range (backdrop _ z) := by
  refine (congrArg Hom.range (ground_op W (backdrop _ z) p)).trans ?_
  exact (GOp.range_eq _ (by rw [Rep.deg_op, FLbl.deg_ofWalls, sub_add_cancel])).symm

def panel (w : DWall ι) : DFace ι := DFace.add ⊥ w 1

omit [∀ b, Finite (ι b)] in
theorem cuts (w : DWall ι) : DFace.Cuts ⊥ (panel w) w 1 :=
  (DFace.bottom_free w).cuts one_pos

omit [∀ b, Finite (ι b)] in
theorem support_panel (w : DWall ι) : (panel w).support = {w} := by
  classical
  rw [(cuts w).support, DFace.support_bot]
  simp

def polarityShard (w : DWall ι) : Bool → Shard ι
  | false => .wall (w.single 1)
  | true => ⟨0, panel w⟩

@[implicit_reducible]
def polarityStrip (z : ℝ) (w : DWall ι) := strip W z (polarityShard w)

variable (z : ℝ) (w : DWall ι)

theorem vol_layer (r : Bool) :
    ((polarityStrip W z w).layer r).vol =
      (if r then (panel w).cap (backdrop _ z)
       else (⊥ : DFace ι).cap (backdrop _ z - w.cost)) := by
  refine (vol_vx W (polarityShard w r).face
    (backdrop _ z - (polarityShard w r).neg.weight)).trans ?_
  cases r
  · dsimp [polarityShard, Shard.wall]
    rw [DWall.weight_single _ one_pos.le, one_smul]
  · simp [polarityShard]

theorem incl_top : ((polarityStrip W z w).incl true).range = ⊤ :=
  image_zero W z

private theorem proj_neg : Function.Bijective ((polarityStrip W z w).proj false) := by
  let x := (polarityShard w false).chip (backdrop _ z)
  change Function.Bijective (groundAct W.d x.src x.src 1)
  rw [groundAct_one]
  exact Function.bijective_id

private theorem cut_exact (A : DWidth ι) :
    (groundAct W.d (vx ⊥ (A - (w.single 1).weight)) (vx ⊥ A) (.ofWalls (w.single 1))).LExact
      (groundAct W.d (vx ⊥ A) (vx (panel w) A) (.ofWalls 0)) := by
  rw [ground_op, ground_res]
  exact (W.reg ι).cut _ _ (cuts w)
    (by rw [DWall.weight_single _ one_pos.le, sub_add_cancel])

variable [C.Full]

theorem polarity_valid
    (mass : ((polarityStrip W z w).layer false).vol + ((polarityStrip W z w).layer true).vol =
      (exposure W ι z).vol) :
    (polarityStrip W z w).Valid := by
  let A := backdrop ι z
  let x := vx ⊥ A
  let f := groundAct W.d (vx ⊥ (A - (w.single 1).weight)) x (.ofWalls (w.single 1))
  let g (B) := groundAct W.d (vx ⊥ B) (vx (panel w) B) (.ofWalls 0)
  let A' := A - (0 : DWallPos ι).weight
  have e : A' = A := by simp [A']
  have exactSeq : f.LExact (g A) := cut_exact W w A
  refine SpanFil.bool_valid _ (incl_top W z w) ?_ (proj_neg W z w).1 ?_ mass
  · rintro (_ | _)
    · exact (proj_neg W z w).2
    · change Function.Surjective (g A')
      rw [e]
      apply surj exactSeq
      -- second layer evaluated at A', not A
      rw [show (W.d ι).obj (vx (panel w) A) = (W.d ι).obj (vx (panel w) A') by rw [e]]
      exact mass
  · change (groundAct W.d (vx ⊥ A') (vx ⊥ A) 1).map (g A').ker ≤ f.range
    rw [e, groundAct_one, Hom.id_map]
    exact (show f.range = (g A).ker from exactSeq.2).ge

end

theorem backdrop_diag (ι) (z : ℝ) :
    backdrop ι z = DWidth.diag (fun _ _ => z) := by
  funext b
  change z • (1 : Herm (ι b) ℝ) = Herm.diag _
  rw [← Herm.diag_one, ← Herm.diag_smul]
  congr 1; funext; exact mul_one _

theorem Wide.pos (z : Wide) : 0 < z.val := (show (0 : ℝ) < 2 by norm_num).trans z.property

section

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

private theorem cap_active (b : Bool) (empty : IsEmpty (ι (!b)))
    (f : DFace ι) (hf : f (!b) = ⊥) (A : DWidth ι) :
    f.cap A = (f b).cap (A b) := by
  have h : (f (!b)).cap (A (!b)) = 1 := by
    rw [hf, Face.cap_bot, Subsingleton.elim (A (!b)) 1, Herm.delta_one]
  cases b
  · change (f true).cap (A true) = 1 at h
    rw [DFace.cap, h, mul_one]
  · change (f false).cap (A false) = 1 at h
    rw [DFace.cap, h, one_mul]

private theorem bot_backdrop (z : Wide) (b) :
    (⊥ : Face (ι b) ℝ).cap (backdrop ι z.val b) = z.val ^ Nat.card (ι b) := by
  change (⊥ : Face (ι b) ℝ).cap (z.val • 1) = _
  rw [Face.cap_bot, Herm.delta_smul (Wide.pos z).le, Herm.delta_one, mul_one]

theorem exposure_vol (z : Wide) (b : Bool) (empty : IsEmpty (ι (!b))) :
    (exposure W ι z.val).vol = z.val ^ Nat.card (ι b) :=
  (vol_vx W ⊥ (backdrop _ z.val)).trans <|
    (cap_active b empty _ rfl _).trans (bot_backdrop z b)

end

abbrev Duet (b : Bool) := DSum (DOne b) (DOne b)

namespace Duet

variable (b : Bool)

theorem one_empty : IsEmpty (DOne b (!b)) := DOne.isEmpty (by simp)

theorem empty : IsEmpty (Duet b (!b)) := by
  let := one_empty b
  infer_instance

theorem card : Nat.card (Duet b b) = 2 := by
  simp [Duet, DSum, Nat.card_eq_fintype_card]

def left : Duet b b := .inl (.star b)
def right : Duet b b := .inr (.star b)

theorem distinct : left b ≠ right b := by intro h; cases h

def col := Col.pair (left b) (right b)
def fence : DWall (Duet b) := ⟨b, (col b).wall 0⟩
def shard := polarityShard (fence b)

variable (z : Wide)

private theorem span :
    (backdrop (Duet b) z.val b).span ((col b).vec ℝ) = z.val * 2⁻¹ := by
  classical
  change (z.val • (1 : Herm (Duet b b) ℝ)).span _ = _
  rw [Herm.span_smul, Herm.span, Herm.inv_one, Herm.quad_one, col,
    Col.vec_pair (distinct b), Col.vec_axis, Col.vec_axis]
  simp [dotProduct_add, distinct b, (distinct b).symm]
  norm_num

private theorem face_mass :
    ((⊥ : Face _ ℝ).add ((col b).wall 0) 1).cap (backdrop (Duet b) z.val b) = 2 * z.val := by
  have hz := Wide.pos z
  have hp : (backdrop (Duet b) z.val b).PD := Herm.pd_one.smul hz
  rw [Face.cap_bot_add _ _ one_pos hp,
    ← Face.cap_bot, bot_backdrop, card, span]
  field_simp

theorem positive_mass :
    (panel (fence b)).cap (backdrop _ z.val) = 2 * z.val := by
  rw [cap_active b (empty b), panel, fence, DFace.add_mk]
  · exact face_mass b z
  · simp [panel, fence, DFace.add]

theorem negative_mass :
    (⊥ : DFace (Duet b)).cap (backdrop _ z.val - (fence b).cost) =
      z.val ^ 2 - 2 * z.val := by
  rw [cap_active b (empty b) _ rfl, Pi.sub_apply,
    show (fence b).cost b = _ from (fence b).cost_fst]
  change (⊥ : Face _ ℝ).cap (_ - ((col b).wall 0).sq ℝ) = _
  rw [← one_smul ℝ (((col b).wall 0).sq ℝ),
    (Face.bottom_free _).cap_sub one_pos,
    bot_backdrop, card, face_mass, max_eq_left]
  rw [sq, ← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr z.property.le) (Wide.pos z).le

theorem vol_pair :
    (exposure W (Duet b) z.val).vol = z.val ^ 2 := by
  rw [exposure_vol _ z b (empty b), card]

theorem singleton_pos :
    0 < (exposure W (DOne b) z.val).vol := by
  rw [exposure_vol _ z b (one_empty b)]
  exact pow_pos (Wide.pos z) _

end Duet

/-! ## Tests -/

abbrev Stamp := ℤ × ℝ

section

variable {ι κ : Bool → Type} (b : Bool) (i : ι b)

def axisCut (x : Stamp) : DWallPos ι :=
  DWall.single ⟨b, (Col.axis i).wall x.1⟩ x.2

theorem axisCut_zero : axisCut b i 0 = 0 := DWall.single_zero _

theorem axisCut_lift [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    (x) (d : DInc ι κ) :
    (axisCut b i x).lift d.toEmb = axisCut b (d b i) x := by
  rw [DWallPos.lift_pad, axisCut, DWall.pad_single,
    DWall.pad_mk, Wall.pad_wall, Col.pad_axis]
  rfl

end

namespace Duet

variable (b : Bool) (z : Wide)

def stampTest (x : Stamp) : (exposure W (DOne b) z.val).Cut :=
  image W z.val (axisCut b (.star b) x)

theorem test_zero : stampTest W b z 0 = ⊤ := by
  rw [stampTest, axisCut_zero, image_zero]

def mixEqv : DEquiv (DSum (DOne b) (DOne b)) (Duet b) := .refl _
@[implicit_reducible]
def cell : Celluloid C Stamp where
  A := exposure W (DOne b) z.val
  B := exposure W (DOne b) z.val
  a_pos := singleton_pos W b z
  b_pos := singleton_pos W b z
  Y := exposure W (Duet b) z.val
  mix := merge W z.val (mixEqv b)
  pair := strip W z.val (shard b)
  left := stampTest W b z
  right := stampTest W b z

theorem layer_vol (r : Bool) :
    ((cell W b z).pair.layer r).vol =
      (if r then 2 * z.val else z.val ^ 2 - 2 * z.val) :=
  (vol_layer W z.val (fence b) r).trans (by rw [positive_mass, negative_mass])

theorem valid [C.Full] : (cell W b z).Valid := by
  have e : ((cell W b z).pair.layer false).vol + ((cell W b z).pair.layer true).vol =
      (exposure W (Duet b) z.val).vol := by
    simp [layer_vol, vol_pair]
  exact ⟨polarity_valid W z.val (fence b) e, incl_top ..⟩

theorem mix_test (x y) :
    (cell W b z).mix.hom.map ((cell W b z).left x ⊗ₛ (cell W b z).right y) =
    image W z.val (axisCut b (left b) x + axisCut b (right b) y) := by
  refine (merge_image W z.val (mixEqv b)
    (axisCut b (.star b) x) (axisCut b (.star b) y)).trans ?_
  rw [DIso.joinPos, DEquiv.toIso_left_eq, DEquiv.toIso_right_eq,
    axisCut_lift, axisCut_lift]
  rfl

theorem left_zero : (cell W b z).left 0 = ⊤ := test_zero ..
theorem right_zero : (cell W b z).right 0 = ⊤ := test_zero ..

theorem mix_cross (x y) :
    (cell W b z).mix.hom.map (((cell W b z).left x).cross ((cell W b z).right y)) =
    image W z.val (axisCut b (left b) x) ⊔ image W z.val (axisCut b (right b) y) := by
  rw [Cut.cross]
  nth_rw 1 [← right_zero W b z]
  rw [← left_zero W b z,
    Hom.map_sup, mix_test W b z x 0, mix_test W b z 0 y, axisCut_zero, axisCut_zero,
    add_zero, zero_add]

theorem mix_negative :
    (cell W b z).mix.hom.map (cell W b z).negative =
    image W z.val ((fence b).single 1) := by
  rw [Celluloid.negative, Celluloid.range_spans, Iso.hom_symm_map]
  rfl

variable [C.Full]

omit [C.Tensor] in
private theorem dist_inf_bound {X Y : C.Obj} (e : X ≅ₒ Y) {n : ℕ} (d : X.Cut)
    (x : Fin n → X.Cut) :
    dist d (⨅ i, x i) ≤ dist (e.hom.map d) (⨅ i, e.hom.map (x i)) := by
  have h : e.hom.map (⨅ i, x i) = ⨅ i, e.hom.map (x i) :=
    map_iInf (e.hom.rIso e.bijective).toOrderIso _
  rw [← h]
  simpa using e.symm.hom.dist_map_le (e.hom.map d) (e.hom.map (⨅ i, x i))

private theorem triangle_bound (h : W.TriangleEstimate)
    {s : ℚ} (hs : 0 < s) (hs' : s < 1 / 250) (J : Finset ℤ) (hJ : 8 ≤ J.card * s) :
    dist (image W four.val ((fence b).single 1))
      (J.inf fun j =>
        image W four.val (axisCut b (left b) (j,s)) ⊔
          image W four.val (axisCut b (right b) (-j,1-s))) ≤ (s : ℝ) * 16 := by
  have v : (exposure W (Duet b) four.val).vol = 16 := by rw [vol_pair]; norm_num [four]
  rw [← v]
  simp only [image_range]
  have g := (h (Duet b) b (left b) (right b) (distinct b) (card b) (empty b) _
    (backdrop_diag _ four.val)).2 s hs hs' J hJ
  exact (dist_rank_of_le g.1).trans_le g.2

theorem clear (h : W.TriangleEstimate) : (cell W b four).Clear where
  left := ⟨0, left_zero ..⟩
  right := ⟨0, right_zero ..⟩
  approx δ hd := by
    obtain ⟨s,hs,g⟩ := exists_rat_btwn (lt_min (show (0 : ℝ) < 1 / 250 from by norm_num)
      (show 0 < δ / 16 from by positivity))
    have hs0 : 0 < s := by exact_mod_cast hs
    have hs1 : s < 1 / 250 := by
      apply (Rat.cast_lt (K := ℝ)).mp
      push_cast
      exact (lt_min_iff.mp g).1
    have hs2 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp (lt_min_iff.mp g).2
    obtain ⟨n,hn⟩ := exists_nat_gt (8 / s)
    let j : Fin n ↪ ℤ := ⟨fun i => i.val, fun _ _ e => Fin.ext (Int.ofNat_inj.mp e)⟩
    have t := triangle_bound W b h hs0 hs1 (Finset.univ.map j)
      (by simpa using ((div_lt_iff₀ hs0).mp hn).le)
    refine ⟨n, fun i => (j i, s), fun i => (-j i, 1-s), ?_⟩
    refine (dist_inf_bound (cell W b four).mix _ _).trans_lt ?_
    simp only [mix_negative, mix_cross]
    refine lt_of_le_of_lt ?_ hs2
    rw [Finset.inf_map] at t
    simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true] at t
    exact t

end Duet

def reel (z : Wide) : Reel C Stamp where
  slot b := Duet.cell W b z

@[implicit_reducible]
def reelSet [C.Full] (h : W.TriangleEstimate) : ReelSet C where
  I := Stamp
  r := reel W
  valid z b := Duet.valid W b z
  clear b := Duet.clear W b h
  pair_vol z b := Duet.vol_pair W b z
  layer_vol b r :=
    (Duet.layer_vol W b four r).trans (by cases r <;> norm_num [four])

end OAI.NumberTheory.BSD.C05.Initial
