module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Tidebag.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Colours on the total pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat QSlot Twist

namespace Tidebag

variable {α α' : Type} {b : Budget α} {β : α → Type} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

/-! ## Boolean action -/

namespace Pool

section
variable {K : Type 1} [Category.{0} K] [Preadditive K]
  {X : Sh Unit (OTb b.loose Unit) (Obj K)}
  {lo hi : Unit → Ctrl b.loose.u ℝ}
  (p : Pool b.loose β)
  (pm : IsPMat (blankRays b Unit) X)
  (fr : IsFrame lo hi FrameRule (RΓ X))

include pm fr

omit [∀ i, Fintype (β i)] in
lemma across {m n} (h : Disjoint m n) (d) : IsIso (inc (QSlot X [p.cut m]) (p.cut n) d) := by
  refine (pm.toIsSheaf.iso_qslot_iff (fr.regular_single pm.toIsSheaf _)).mpr ?_ d
  unfold SlotAcyclic cut
  exact fr.cr () (p.pole_apart h.symm)

lemma tint (m) : Tint (QSlot X [p.cut ⊤]) (p.cut m) (p.cut mᶜ) := by
  rw [← p.cut_sum m]
  exact Tint.slot _ (p.across pm fr disjoint_compl_right)
    (p.across pm fr disjoint_compl_left)

def paint : Leg.Painted (QSlot X [p.cut ⊤]) (∀ i, Finset (β i)) where
  cost := p.cut
  cheap := p.cut_bot.le
  mono := p.cut_mono
  charge := p.cut_charge
  tint := p.tint pm fr

end
end Pool

variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  (u : Bill C P b B () c) (p : Pool b.loose β) (d : OTb b.loose Unit)

/-! ## Stability and locality on the ordinary diagram

As in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/PinBatch.lean` on legs (there for specific pin batches).
-/

lemma ordinaryPM : IsPMat (blankRays b Unit) u.X := C.model.isPMat u.valid

lemma ordinaryReg (s) : Regular u.X [s] :=
  u.frameX.regular_single (ordinaryPM u).toIsSheaf _

abbrev whole := QSlot u.X [p.cut ⊤]

abbrev colours := p.paint (ordinaryPM u) u.frameX

lemma brush (m) : Tint (whole u p) (p.cut m) (p.cut mᶜ) := p.tint (ordinaryPM u) u.frameX m

variable (q : α' → α)

abbrev up (b : Budget α) (q : α' → α) :
    TMap (OTb b.loose Unit) (OTb (b.loose.comp q) Unit) :=
  reindexMap q (.refl _)

omit [∀ i, Fintype (β i)] in
lemma up_cut (m) : (up b q).cut (p.cut m) = (p.pull q).cut (fun i => m (q i)) :=
  Subtype.ext (reindex_unary ..)

lemma cuts : ∀ s, s ∈ [(p.pull q).cut ⊤] ↔ s ∈ [p.cut ⊤].map (up b q).cut := by
  rw [List.map_cons, List.map_nil, up_cut]
  exact fun _ => Iff.rfl

lemma descend : (u.pullTxn q).Descends [p.cut ⊤] [(p.pull q).cut ⊤] :=
  (u.pullTxn q).descends (reindexMap_rays q _) (ordinaryPM u).toIsWeak
    (ordinaryPM (u.pull q)).toIsWeak (ordinaryPM u).conc_high
    (ordinaryReg u _) (ordinaryReg (u.pull q) _) (cuts p q)

abbrev reattach :
    Txn (Obj.change (VP.reindex q)) (up b q) (whole u p) (whole (u.pull q) (p.pull q)) :=
  (u.pullTxn q).qslot (descend u p q)

variable {d} {U : House C.R b.loose B} (r : RepAt (whole u p) d U)

lemma brush_eq (m) : (brush u p m).proj = (colours u p).proj m := rfl

private lemma γsum {K : Type*} [Category* K] [Abelian K]
    {X : Sh Unit (OTb b.loose Unit) K} {ι : Type} (f : ι → End X) (s : Finset ι) :
    Γmap (∑ i ∈ s, f i) = ∑ i ∈ s, Γmap (f i) :=
  (sectionsFunctor _ _ _).map_sum (fun i => (f i : X ⟶ X)) _

def project (m : ∀ i, Finset (β i)) : U ⟶ U := r.send r ((Γmap (brush u p m).proj).app d)

private lemma echo {T V : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {H K : Type 1} [Category.{0} H] [Category.{0} K] [Preadditive H] [Preadditive K]
    {F : H ⥤ K} [F.Additive] {X : Sh Unit T (Obj H)} {Y : Sh Unit V (Obj K)} {τ : TMap T V}
    {p q : Cut T} {p' q' : Cut V}
    (S : Txn (Obj.change F) τ X Y) (d : T) (l : Tint X p q) (j : Tint Y p' q')
    {u : H} (r : RepAt X d u)
    (hp : τ.cut p = p') (hq : τ.cut q = q') :
    (r.viaTxn S).send (r.viaTxn S) ((Γmap j.proj).app (τ d)) =
      F.map (r.send r ((Γmap l.proj).app d)) :=
  S.viaTxn_send S r r (Leg.echo_tint S d l j hp hq)

lemma stable (m) :
    project (u.pull q) (p.pull q) (r.viaTxn (reattach u p q)) (fun i => m (q i)) =
      (VP.reindex q).map (project u p r m) := by
  unfold project
  have k :=
    echo (reattach u p q) d (brush u p m)
      (brush (u.pull q) (p.pull q) (fun i => m (q i))) r (up_cut p q m) (up_cut p q mᶜ)
  exact k

lemma orthogonal (m n) (h : Disjoint m n) :
    project u p r m ≫ project u p r n = 0 := by
  unfold project
  rw [← RepBy.send_comp, brush_eq, brush_eq, ← NatTrans.comp_app, ← Γmap_comp, ← End.mul_def,
    ← Leg.Painted.proj_inf, h.symm.eq_bot, Leg.Painted.proj_bot]
  erw [Γmap_zero]
  exact RepBy.send_zero _ _

lemma colour_local : Leg.BatchLocal U β (project u p r) where
  top := by
    rw [project, brush_eq, Leg.Painted.proj_top]
    change r.send r ((Γmap (𝟙 _)).app d) = _
    simp
  sum m h s := by
    unfold project
    rw [brush_eq, Leg.Painted.proj_sum _ _ h]
    erw [γsum (b := b), NatTrans.app_sum, RepBy.send_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [brush_eq])
  locality i m n h := by
    have k : (VP.reindex (fun _ : Unit => i)).map (project u p r m) =
        (VP.reindex (fun _ : Unit => i)).map (project u p r n) := by
      rw [← stable, ← stable]
      exact congrArg _ (funext fun _ => h)
    exact congrArg (fun f => f.raw ()) k

/-! ## Assembly on ordinary sections -/

variable (d)

abbrev CutSlot (m) := (Γ (QSlot u.X [p.cut m])).obj d

abbrev onto (m) : CutSlot u p d ⊤ ⟶ CutSlot u p d m :=
  (Γmap (shrink _ (p.cut_mono le_top))).app d

abbrev fill (m) : CutSlot u p d m ⟶ CutSlot u p d ⊤ :=
  (Γmap (into (brush u p m))).app d

lemma fill_onto (m) : fill u p d m ≫ onto u p d m = 𝟙 _ := by
  rw [fill, onto, ← NatTrans.comp_app, ← Γmap_comp, into_shrink, Γmap_id, NatTrans.id_app]

lemma onto_fill (m) : onto u p d m ≫ fill u p d m = (Γmap (brush u p m).proj).app d := by
  rw [fill, onto, ← NatTrans.comp_app, ← Γmap_comp, shrink_into]

lemma rel_project (m) :
    r.Rel r (onto u p d m ≫ fill u p d m) (project u p r m) := by
  rw [onto_fill, project]
  exact r.rel_send ..

local notation "π₁" => Sigma.fst (β := β)
local notation "d'" => up b π₁ d

abbrev Piece := CutSlot (u.pull π₁) (p.pull π₁) d' (dot β)

@[instance_reducible] def spray :
    (Obj.change (VP.fan β)).obj (CutSlot u p d ⊤) ⟶ Piece u p d :=
  ((reattach u p π₁).app d).hom ≫ onto ..

@[instance_reducible] def pour :
    Piece u p d ⟶ (Obj.change (VP.fan β)).obj (CutSlot u p d ⊤) :=
  (fill ..) ≫ ((reattach u p π₁).app d).inv

lemma decompose (rep : (reps _).essImage (CutSlot u p d ⊤))
    (rep' : (reps _).essImage (Piece u p d)) (h : b.loose.Batch β) :
    let a := (VP.adj h).change.lift (spray u p d)
    let b := (VP.adj h).change.desc (pour u p d)
    a ≫ b = 𝟙 _ ∧ b ≫ a = 𝟙 _ := by
  obtain ⟨U, ⟨r⟩⟩ := RepBy.exists_repBy rep
  exact collect (colour_local u p r) (colour_local (u.pull π₁) (p.pull π₁) _)
    (stable u p π₁ r) (orthogonal u p r)
    ((reattach u p π₁).app d) (r.rel_viaTxn _) rep' (rel_project ..) (fill_onto ..) h

end Tidebag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
