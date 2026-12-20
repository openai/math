module

public import OAI.NumberTheory.BSD.C02.Mosaic.Capped
public import OAI.NumberTheory.BSD.C02.Mosaic.Replica
public import OAI.NumberTheory.BSD.C02.Launch.Box

/-!
# Generic tiles of cuts

Unlike capped points, these come directly from a linear box
system, since indicators sit in a single window in each register.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open HeckeWeil.AR Atom Shape Wire
variable {F : Frame} [Copies F] (W : Web F) [Lat W] [Conic W] [AllTight W] [Blocks W]
  {a b : Atom F} {I J : Slots}

namespace Indicators


abbrev box (a : Atom F) : Win.Box where
  L I := Obj (W (reg I a))
  mix I := objMix I
  perm _ _ e := objAct (perm e _)
  block I J p := objAct (Win.fuse I J a.reg) (objStack I p)

theorem ind_perm (e : I ≃ J) (p : box W a I) :
    ind ((box W a).perm I J e p) = perm e _ ▷ᵍ ind p := ind_objAct ..

theorem ind_mix (g : I.GLQ) (p : box W a I) :
    ind ((box W a).mix I g p) = mix I g (ind p) := ind_objMix ..

theorem ind_block (p : I → box W a J) :
    ind ((box W a).block I J p) = Win.block I J (fun i => ind (p i)) :=
  (ind_objAct ..).trans (congrArg _ (ind_objStack ..))

abbrev window (a : Atom F) := Scores.box W zero_le_one a

def emb (a : Atom F) : (box W a).Hom (window W a) where
  app _ p := ⟨ind p,(Scores.mem ..).mpr (inCap_ind _)⟩
  map_bot I := Subtype.ext (by
    change ind (⊥ : Obj (W (reg I a))) = Win.diag I (anchor 0)
    rw [ind_bot,Scores.diag_anchor,anchor_zero])
  map_top I := Subtype.ext ((ind_top).trans (Scores.diag_anchor ..).symm)
  map_inf _ _ _ := Subtype.ext (ind_inf ..)
  map_sup _ _ _ := Subtype.ext (ind_sup ..)
  map_mix _ _ _ := Subtype.ext (ind_mix ..)
  map_perm _ _ _ _ := Subtype.ext (ind_perm ..)
  map_block _ _ _ := Subtype.ext (ind_block ..)

def inv (x : window W a I) : box W a I := cut x.val 1

theorem inv_emb (p : box W a I) : inv W (emb W a I p) = p := cut_ind_one _

theorem inv_block (x : I → window W a J) :
    inv W ((window W a).block I J x) = (box W a).block I J (fun i => inv W (x i)) := by
  change cut (Win.block I J (fun i => (x i).val)) 1 = _
  rw [Win.block,cut_act,cut_stack]; rfl

theorem inv_axis (i : I) (x : window W a J) :
    inv W ((window W a).axis I J i x) = (box W a).axis I J i (inv W x) := by
  rw [Win.Box.axis,inv_block,Win.Box.axis]
  refine congrArg _ (funext fun j => ?_)
  unfold Slots.only
  split
  · rfl
  · exact (congrArg (inv W) ((emb W a).map_bot J).symm).trans (inv_emb W _)

theorem linear [Windows W] (a : Atom F) : (box W a).Linear := by
  have h : (window W a).Linear := Win.box_linear _
  apply h.restrict (emb W a) (fun I => Function.LeftInverse.injective (inv_emb W))
  intro I J i p hp
  have k := (emb W a).mono _ hp
  rw [Win.Box.Hom.map_axis,Win.Box.Hom.map_top] at k
  obtain ⟨x,hx⟩ := h.full _ _ _ _ k
  exact ⟨inv W x, by rw [← inv_axis,hx,inv_emb]⟩

def actIso {A B : F} (g : A ⟶ᵍ B) : Obj (W A) ≃o Obj (W B) where
  toFun := objAct g
  invFun := objAct g⁻¹ᵍ
  left_inv _ := ind_inj.mp (by rw [ind_objAct,ind_objAct,Web.inv_act])
  right_inv _ := ind_inj.mp (by rw [ind_objAct,ind_objAct,Web.act_inv])
  map_rel_iff' {p q} := by
    change objAct g p ≤ objAct g q ↔ _
    rw [← ind_le_ind_iff,ind_objAct,ind_objAct,le_act_iff,ind_le_ind_iff]

def iso (u : I → Move a b) : box W a I ≃o box W b I :=
  actIso W (F.ctrl I (fun i => (u i).g))

theorem ind_iso (u : I → Move a b) (p : box W a I) :
    ind (iso W u p) = F.ctrl I (fun i => (u i).g) ▷ᵍ ind p := ind_objAct ..

def op (p : box W a I) (q : box W b J) : box W (a.mul b) (I.prod J) :=
  objAct (zip I J _ _) (cutBox p q)

theorem ind_op (p : box W a I) (q : box W b J) :
    ind (op W p q) = rect (ind p) (ind q) := by
  rw [op,ind_objAct,cutBox,ind_inf,ind_cylR,ind_cylL,Lat.act_inf]
  rfl

variable [Windows W]

@[implicit_reducible]
def suite : Suite F where
  B := box W
  linear := linear W
  ctrl := iso W
  refl p := ind_inj.mp (by rw [ind_iso,Scores.ctrl_refl])
  trans u v p := ind_inj.mp (by rw [ind_iso,ind_iso,ind_iso,Scores.ctrl_trans'])
  perm v e p := ind_inj.mp (by rw [ind_iso,ind_perm,ind_perm,ind_iso,ctrl_perm_array])
  block u p := by
    apply ind_inj.mp
    rw [ind_iso,ind_block,ind_block,ctrl_block]
    exact congrArg _ (funext fun _ => (ind_iso ..).symm)
  mix u g p := ind_inj.mp (by rw [ind_iso,ind_mix,ind_mix,ind_iso,Scores.ctrl_mix])

@[implicit_reducible]
def tiles := (suite W).tiles

instance : (tiles W).Mixing := inferInstanceAs ((suite W).tiles.Mixing)
instance : (tiles W).Projective := inferInstanceAs ((suite W).tiles.Projective)
instance : (tiles W).Bounds := inferInstanceAs ((suite W).tiles.Bounds)

@[implicit_reducible]
def onWeb : (tiles W).OnWeb W .rectangle where
  score := ind
  inj h := ind_inj.mp h
  cap p := (inCap_ind p).capped
  inf _ _ := ind_inf ..
  sup _ _ := ind_sup ..
  perm := ind_perm W
  block := ind_block W
  ctrl := ind_iso W
  mix := ind_mix W
  op := op W
  score_op := ind_op W
  one := ⊤
  score_one := ind_top
  upper _ p := ind_le_one p

instance : (tiles W).Volume := (onWeb W).volume
instance : (tiles W).MixVol := (onWeb W).mixVol
instance : (tiles W).Tensor := (onWeb W).tensor
instance : (tiles W).MixTensor := (onWeb W).mixTensor

theorem rateRow (p : Obj (W (reg I a))) :
    (tiles W).rateRow (a:=a) (I:=I) p = (array I a).mass * len p :=
  congrArg _ (len_ind p)

instance : (tiles W).Standard where
  bot a I := (rateRow W (a:=a) (I:=I) ⊥).trans (by rw [len_bot,mul_zero])
  top a I := (rateRow W (a:=a) (I:=I) ⊤).trans (by rw [len_top,total_obj_one,mul_one])

def plate : Obj (W (reg I a)) ≃o (tiles W).Pt (array I a) :=
  (tiles W).singleIso a I

@[simp]
theorem len_plate (p : Obj (W (reg I a))) :
    len (plate W p) = (array I a).mass * len p :=
  ((tiles W).len_single _).trans (rateRow W p)

theorem dist_plate (p q : Obj (W (reg I a))) :
    dist (plate W p) (plate W q) = (array I a).mass * dist p q := by
  rw [Tiles.dist_pt,RankLat.dist_eq_d1]
  simp only [d1,gap,← map_inf,len_plate,mul_add,mul_sub]


/-- Turn a bijective similarity into a uniform equivalence. -/
def similar {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ Y) (c : ℝ)
    (hc : 0 < c) (he : ∀ x y, dist (e x) (e y) = c * dist x y) : X ≃ᵤ Y where
  toEquiv := e
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K:=⟨c,hc.le⟩) (fun x y => (he x y).le)).uniformContinuous
  uniformContinuous_invFun := by
    apply LipschitzWith.uniformContinuous
    apply LipschitzWith.of_dist_le_mul (K:=⟨c⁻¹,inv_nonneg.mpr hc.le⟩)
    intro x y
    change dist (e.symm x) (e.symm y) ≤ c⁻¹ * _
    rw [le_inv_mul_iff₀ hc,← he,e.apply_symm_apply,e.apply_symm_apply]

def uniform (a : Atom F) (I : Slots) :
    Obj (W (reg I a)) ≃ᵤ (tiles W).Pt (array I a) :=
  similar (plate W).toEquiv _ (mass_pos _) (dist_plate W)

instance : (tiles W).Complete where
  array a I := (uniform W a I).completeSpace_iff.mp inferInstance


def panel : Obj (W (reg I a ▣ reg J b)) ≃o
    (tiles W).Pt ((array I a).box (array J b)) :=
  (actIso W (zip ..)).trans (plate W (a:=a.mul b))

theorem box_plate (p : Obj (W (reg I a))) (q : Obj (W (reg J b))) :
    (tiles W).box (plate W p) (plate W q) = panel W (cutBox p q) :=
  (tiles W).box_single _ _

variable [TrivialCenter W]

theorem cylR_plate (p : Obj (W (reg I a))) (b : Atom F) (J : Slots) :
    (tiles W).box (plate W p) ⊤ = panel W (cylR p (reg J b)) := by
  rw [← map_top (plate W),box_plate]
  exact congrArg _ ((cutRect W _ _).box_top_right p)

theorem cylL_plate (a : Atom F) (I : Slots) (q : Obj (W (reg J b))) :
    (tiles W).box ⊤ (plate W q) = panel W (cylL (reg I a) q) := by
  rw [← map_top (plate W),box_plate]
  exact congrArg _ ((cutRect W _ _).box_top_left q)

omit [Windows W] in
theorem meet (p p' : Obj (W (reg I a))) (q q' : Obj (W (reg J b))) :
    op W (p ⊓ p') (q ⊓ q') = op W p q ⊓ op W p' q' :=
  (congrArg (actIso W _) ((cutRect W _ _).box_inf ..)).trans (map_inf ..)


theorem rate (p : Obj (W (reg I a))) (q : Obj (W (reg J b))) :
    (tiles W).rateRow (op W p q) = (tiles W).rateRow (a:=a) (I:=I) p *
      (tiles W).rateRow (a:=b) (I:=J) q := by
  rw [rateRow,rateRow,rateRow,op,len_objAct,len_cutBox]
  rw [mul_mul_mul_comm _ (len p) _ (len q),← mass_box]

instance : (tiles W).Rectangle where
  meet := meet W
  rate := rate W

instance : (tiles W).Ready where

end Indicators
end OAI.NumberTheory.BSD.C02.Mosaic
