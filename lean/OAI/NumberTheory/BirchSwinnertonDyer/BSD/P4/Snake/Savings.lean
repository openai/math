module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.BundleSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {p q : Cut T}

section Twist

variable {X Y : T ⥤ C}

omit [Abelian C] in
@[reassoc]
lemma inMul_natural (f : X ⟶ Y) (p : Cut T) :
    twMap f (-(p : T)) ≫ inMul Y p = inMul X p ≫ f := by
  ext t
  exact (f.naturality _).symm

omit [Abelian C] in
@[reassoc]
lemma outMul_natural (f : X ⟶ Y) (p : Cut T) :
    f ≫ outMul Y p = outMul X p ≫ twMap f p := by
  ext t
  exact (f.naturality _).symm

lemma quotient_tw {ps : List (Cut T)} {f : X ⟶ Y}
    (h : QSlot.IsQuotient X ps f) (d : T) :
    QSlot.IsQuotient (tw X d) ps (twMap f d) := by
  apply QSlot.IsQuotient.reindex (TMap.translate d)
  change QSlot.IsQuotient X (ps.map id) f
  simpa

omit [Abelian C] in
/-- Multiplication is also cancellable by precomposition if regular on the output. -/
lemma cancel_outMul (h : QSlot.Reg Y p)
    {f g : tw X p ⟶ Y} (e : outMul X p ≫ f = outMul X p ≫ g) :
    f = g := by
  ext t
  let u : t ⟶ t + p := homOfLE (le_add_of_nonneg_right p.2)
  have := h.mono_map u le_rfl
  rw [← cancel_mono (Y.map u), ← f.naturality, ← g.naturality]
  exact NatTrans.congr_app e (t + p)

private lemma save_both (h : QSlot.Reg Y p)
    (f : X ⟶ Y) (e : f ≫ QSlot.π Y [p] = 0) :
    (∃ a, a ≫ inMul Y p = f) ∧ (∃ b, outMul X p ≫ b = f) := by
  let a := (ses_inMul h).lift f e
  have ha : a ≫ inMul Y p = f := (ses_inMul h).lift_f ..
  refine ⟨⟨a,ha⟩, ?_⟩
  let c : tw (tw Y (-(p : T))) p ⟶ Y :=
    { app := fun t => Y.map (eqToHom (add_neg_cancel_right t p))
      naturality := fun _ _ _ => by dsimp [tw]; erw [← Y.map_comp, ← Y.map_comp]; rfl }
  refine ⟨twMap a p ≫ c, ?_⟩
  rw [← Category.assoc, ← outMul_natural, Category.assoc, ← ha]
  congr 1
  ext t
  dsimp [c,outMul,inMul,tw]
  erw [← Y.map_comp]
  rfl

end Twist

variable {X Y : Bundle S C} {F G : List (Edge ι)}

namespace Bundle

variable (X)

/-- Slot of a twisted bundle. -/
def slotTwist (F) (d) : (X.twist d).slot F ≅ tw (X.slot F) d :=
  ((X.twist d).quotient F).iso (quotient_tw (X.quotient F) d)

@[reassoc]
lemma π_slotTwist (F) (d) :
    (X.twist d).π F ≫ (X.slotTwist F d).hom = twMap (X.π F) d :=
  QSlot.IsQuotient.fac_iso_hom ..

def collect (p : Cut T) : On [] (X.twist (-(p : T))) X :=
  .ofHom (inMul X.obj p)

def invest (p : Cut T) : On [] X (X.twist p) :=
  .ofHom (outMul X.obj p)

@[simp] lemma collect_hom (p) : (X.collect p).hom = inMul X.obj p :=
  On.ofHom_hom _

@[simp] lemma invest_hom (p) : (X.invest p).hom = outMul X.obj p :=
  On.ofHom_hom _

lemma collect_ar (p) (F) :
    (X.collect p).ar F .nil =
    (X.slotTwist F (-(p : T))).hom ≫ inMul (X.slot F) p := by
  rw [← cancel_epi ((X.twist _).π F), On.π_ar, collect_hom, π_slotTwist_assoc]
  exact (inMul_natural (X.π F) p).symm

lemma invest_ar (p) (F) :
    (X.invest p).ar F .nil =
    outMul (X.slot F) p ≫ (X.slotTwist F p).inv := by
  rw [← cancel_mono (X.slotTwist F p).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
     ← cancel_epi (X.π F), On.π_ar_assoc, invest_hom, π_slotTwist]
  exact (outMul_natural (X.π F) p).symm

variable {X}

lemma twist_slot_reg {d} (h : QSlot.Reg (X.slot F) p) :
    QSlot.Reg ((X.twist d).slot F) p := by
  apply QSlot.Reg.of_iso _ (X.slotTwist F d).symm
  exact QSlot.Reg.reindex (TMap.translate d) h

lemma mono_collect (h : QSlot.Reg (X.slot F) p) :
    Mono ((X.collect p).ar F .nil) := by
  have := (ses_inMul h).mono
  rw [collect_ar]
  infer_instance

lemma cancel_collect (h : QSlot.Reg (X.slot F) p)
    {Z : T ⥤ C} {f g : Z ⟶ (X.twist (-(p : T))).slot F}
    (e : f ≫ (X.collect p).ar F .nil = g ≫ (X.collect p).ar F .nil) : f = g :=
  letI := mono_collect h
  (cancel_mono _).mp e

lemma cancel_invest {Z : T ⥤ C} (h : QSlot.Reg Z p)
    {f g : (X.twist p).slot F ⟶ Z}
    (e : (X.invest p).ar F .nil ≫ f = (X.invest p).ar F .nil ≫ g) : f = g := by
  rw [invest_ar, Category.assoc, Category.assoc] at e
  exact (cancel_epi _).mp (cancel_outMul h e)

end Bundle

namespace On

/-- Savings of a cut as witnessed by vanishing modulo it. -/
def Savings (f : On F X Y) (p : Cut T) : Prop :=
  f.ar F .refl ≫ QSlot.π (Y.slot F) [p] = 0

variable {f : On F X Y}

lemma Savings.collect (s : f.Savings p) (h : QSlot.Reg (Y.slot F) p) :
    ∃ a : On F X (Y.twist (-(p : T))), a.post (Y.collect p) = f := by
  obtain ⟨a,ha⟩ := (save_both h _ s).1
  refine ⟨.of (a ≫ (Y.slotTwist ..).inv), ext ?_⟩
  rw [post_ar, of_ar, Bundle.collect_ar, Category.assoc, Iso.inv_hom_id_assoc, ha]

lemma Savings.invest (s : f.Savings p) (h : QSlot.Reg (Y.slot F) p) :
    ∃ a : On F (X.twist p) Y, a.pre (X.invest p) = f := by
  obtain ⟨a,ha⟩ := (save_both h _ s).2
  refine ⟨.of ((X.slotTwist ..).hom ≫ a), ext ?_⟩
  rw [pre_ar, of_ar, Bundle.invest_ar, Category.assoc, Iso.inv_hom_id_assoc, ha]

private lemma inMul_zero {X : T ⥤ C} (h : QSlot.Killed X q) :
    inMul X q = 0 := by
  ext t
  exact h.eq_zero _ (by simp)

lemma savings_collect (h : QSlot.Killed (QSlot (X.slot F) [p]) q) :
    ((X.collect q).more (G := F) .nil).Savings p := by
  rw [Savings, more_ar, Bundle.collect_ar, Category.assoc, ← inMul_natural,
    inMul_zero h, comp_zero, comp_zero]

private lemma outMul_zero {X : T ⥤ C} (h : QSlot.Killed X q) :
    outMul X q = 0 := by
  ext t
  exact h.eq_zero _ le_rfl

lemma savings_invest (h : QSlot.Killed (QSlot (X.slot F) [p]) q) :
    ((X.invest q).more (G := F) .nil).Savings p := by
  let z := QSlot.π_isQuotient (tw (X.slot F) q) [p]
  rw [Savings, more_ar, Bundle.invest_ar, Category.assoc, ← QSlot.π_map, ← Category.assoc]
  rw [← (quotient_tw (QSlot.π_isQuotient (X.slot F) [p]) q).fac_iso_hom z]
  rw [← outMul_natural_assoc, outMul_zero h, zero_comp, comp_zero, zero_comp]

end On
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
