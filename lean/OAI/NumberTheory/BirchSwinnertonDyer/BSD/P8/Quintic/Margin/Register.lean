module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Corners
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Tickets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Link

/-!
# Equations for the two arms
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open P6.Three89 (F1 R)
open Opening hiding L

attribute [local instance] Opening.field

abbrev cc := Opening.c
abbrev W := Opening.W
abbrev T := Opening.T

def lamp := (oriented cc.u cc.sq).choose

opaque variant : Σ U, Twist lamp F1.toAV U :=
  ⟨_,(leaf lamp F1.toAV).symm⟩

def F' := variant.1
def right : Twist lamp F1.toAV F' := variant.2
abbrev b' := hub F' Opening.labeling cc.emb
abbrev Y := res F' Opening.labeling cc.emb
abbrev left := right.left W Y rfl
abbrev ctr := right.center W Y rfl
abbrev B := Y.absolute.A
abbrev D : Diagram b b' := right.diagram Opening.labeling cc.emb

abbrev p : Pulse lamp ℚ := ⟨cc,.id ℚ _, (oriented cc.u cc.sq).choose_spec⟩

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber (onQ Seq5)
open scoped Classical
open GS.NatHom

lemma plain {U V : AV ℚ} (t : Twist lamp U V) (x) :
    t.through p x = t.e.hom.onBase x :=
  congr($(mapOver_id t.e.hom).onBase x)

lemma cross (x j) :
    (Y.proj j).onBase (ctr.through p x) =
      D.right.send lamp (setup.full x j) := by
  rw [plain]
  change _ = right.col.send _ _
  rw [Twist.sends_zero]
  exact congr($(right.grid_proj W Y j).onBase x)

abbrev letter := Fiber.Point.S

lemma fixed (x) (h : setup.full x = letter.S cc) (g : GalAbs ℚ) :
    g • (ctr.through p x) = ctr.through p x := by
  rw [GS.smul_pts]
  erw [ctr.signed]
  have a := (Fiber.coords_act F1 (onQ g) cc cc x).trans
    ((congrArg _ h).trans (letter.natural ..))
  rw [← h] at a
  split
  · congr 1; exact setup.full.injective (a.trans (_root_.ite_eq_left ‹_›))
  · rw [neg_eq_iff_eq_neg, ← map_neg]
    congr 1
    exact setup.full.injective (a.trans ((_root_.ite_eq_right ‹_›).trans (map_neg ..).symm))

lemma obtain_S :
    ∃ s, ∀ j, D.right.send lamp (T.S j) =
      forward F'.spec (T.i.comp (fieldData.rot j).toAlgHom) s := by
  obtain ⟨x,h⟩ := setup.full.surjective (letter.S cc)
  obtain ⟨y,hy⟩ := Y.X.gal_descend _ (fixed x h)
  refine ⟨evalPts F' Opening.labeling cc.emb y,fun j => ?_⟩
  change D.right.send lamp (letter.S cc j) = _
  rw [←h,←cross,←hy]
  exact F'.resBCoord_eval_map (T.i.comp _).comp_algebraMap y

def row : Seq5 →+ Fiber.Tuple F1 Ω where
  toFun a := ∑ j, a j • Fiber.slide j (letter.R cc)
  map_zero' := by simp
  map_add' := by simp [add_smul,Finset.sum_add_distrib]

lemma row_apply a i :
    row a i = ∑ j, a j • letter.R cc (i+j) := by simp [row,Finset.sum_apply,Fiber.slide]

lemma row_lift a : ∃ x, left.ticket p x = row a := by
  refine left.ticket_range p (fun g => ?_) ?_
  · change cc.act cc (onQ g) _ = if g cc.u = cc.u then _ else _
    simp only [row,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp_rw [map_sum,map_zsmul,cc.act_slide,letter.act_R, show onQ g cc.u = g cc.u by rfl]
    split <;> simp
  · simp [row, Finset.sum_apply]
    rw [Finset.sum_comm]; simp_rw [← Finset.smul_sum,Fiber.sum_slide,letter.sum_R]
    simp

def pay : Seq5 →+ B.pts ℚ where
  toFun a := (row_lift a).choose
  map_zero' := left.ticket_inj p (by rw [(row_lift _).choose_spec,map_zero,map_zero])
  map_add' _ _ := left.ticket_inj p (by
    rw [(row_lift _).choose_spec,map_add,map_add,
      (row_lift _).choose_spec,(row_lift _).choose_spec])

lemma entry a : left.ticket p (pay a) = row a := (row_lift a).choose_spec

lemma read_ticket (x : B.pts ℚ) (j) :
    (Y.proj j).onBase ((emb Y).onBase (B.extend ℚ Ω x)) =
      D.right.send lamp (left.ticket p x j) := by
  let y := (left.through p).symm (B.extend ℚ Ω x)
  have e : B.extend ℚ Ω x = left.through p y := ((left.through p).apply_symm_apply _).symm
  have : (emb Y).onBase (left.through p y) = ctr.through p ((emb W).onBase y) := by
    rw [plain,plain]; rfl
  rw [e,this,cross]
  rfl

lemma B_delta a g :
    D.left.k.app (algebraMap ℚ Ω) (T.z (0,a) g) =
      (r B.spec).act g (Twist.wind p (pay a)) - Twist.wind p (pay a) := by
  refine (left.displacement p (pay a) _ g).mp ?_
  change setup.layout (setup.z (0,a) g) = _
  rw [entry,setup.layout_z]
  ext1 i
  rw [Fiber.write_apply,Twist.mark]
  change (0:ℤ) • _ + (if g cc.u = cc.u then _ else _) =
    (if g cc.u = cc.u then 0 else row a) i
  rw [zero_smul,zero_add]
  split
  · rfl
  · exact (row_apply a i).symm

lemma origin (d : Code) : Origin D (d.1 • R) (pay d.2) (T.z d) := by
  obtain ⟨n,a⟩ := d
  have : T.z (n,a) = T.z (n,0) + T.z (0,a) := by rw [←map_add]; simp
  rw [this]
  exact both D (via_X D (setup.carrier_trace n)
    (setup.carrier_delta n)) (via_B D (Twist.aug_wind p (pay a)) (B_delta a))

def equations : Equations D R T where
  l := lamp
  root := ⟨root,rfl,p.root_eq⟩
  cyclo := cyclo cc
  S := obtain_S.choose
  sends := obtain_S.choose_spec
  R := pay
  formula a := by
    have h := Twist.slot Opening.labeling cc.emb F' 0
    rw [spoke_zero] at h
    change atSlot F'.spec cc.emb _ = _
    rw [h]
    refine (read_ticket (pay a) 0).trans ?_
    rw [entry,row_apply,map_sum]
    simp_rw [zero_add,map_zsmul]
    rfl
  corner _ _ s := ⟨corner_inj D s,corner D s⟩
  origin := origin
  solve d _ _ _ := solve D F'.spec_isAV (origin d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
