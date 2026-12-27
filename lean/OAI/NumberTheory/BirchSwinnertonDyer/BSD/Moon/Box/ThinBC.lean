module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC

/-!
# Base change for thin maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A : Box X} {B : Box Y} {i : ℤ}

theorem bc_thin (p : PB a g f b) (hf : Thin f) (B : Box Y) : BC p.w B := by
  rw [(cart_revPush hf B).bc_iff,shiftCart_dcl _ (cartPush f B).closed.cyc]
  exact ((cartPush f B).bc_thin hf p).cart_thin (hf.bc p)

theorem Cart.bc_thin {e : pull f A ⟶ B} (k : Cart f e i)
    (p : PB a g f b) (hf : Thin f) :
    Cart g (shiftCart p.w e) i :=
  (Box.bc_thin p hf B).cart k

theorem Deg.coord_shift (sq : a ≫ f = g ≫ b) {e : pull f A ⟶ B} (d : Deg i e)
    {v} (w) (h : g w = v) (p : f (a w) = b v) (t) :
    (d.shiftCart sq).coord w h t = d.coord (a w) p t := by
  subst v
  erw [Deg.coord_rfl,shiftCart_apply,Hmap_comp_apply,Hmap_pb_apply a e w,
    Hmap_reindex (A := A) sq.symm,rebase_apply (A := A.H) sq.symm]
  rfl

theorem RCoord_bcMap (sq : a ≫ f = g ≫ b)
    {v} (w) (h : g w = v) (p : f (a w) = b v) (t) :
    RCoord g (pull a B) w h (Hmap (bcMap sq B) v t) =
      RCoord f B (a w) p t := by
  rw [bcMap,RCoord_adj ((deg_rev f B).shiftCart sq)]
  exact (deg_rev f B).coord_shift sq w h p t

/-! ## Base change by a thin bijection -/

theorem isIso_rev_thin (hf : Thin f) (inj : Function.Injective f) (B : Box Y) :
    IsIso (rev f B) :=
  (cartR f B).isIso_thin hf inj

theorem isIso_pb_runit_thin (hf : Thin f) (inj : Function.Injective f) (A : Box X) :
    IsIso (pb f (runit f A)) := by
  have := isIso_rev_thin hf inj (pull f A)
  rw [← isIso_comp_right_iff _ (rev f _),pb_runit_rev]
  infer_instance

theorem isIso_runit_bij (hf : Thin f) (h : Function.Bijective f) (A : Box X) :
    IsIso (runit f A) := by
  refine (deg_runit f A).iso_of_Hmap (fun x ↦ ?_)
  obtain ⟨y,rfl⟩ := h.2 x
  have := isIso_pb_runit_thin hf h.1 A
  rw [← Hmap_pb_apply]
  exact bij_Hmap _ _

theorem cart_id_bij (hf : Thin f) (h : Function.Bijective f) (A : Box X) :
    Cart f (𝟙 (pull f A)) :=
  (cart_iff_adj (deg_id _)).mpr (isIso_runit_bij hf h A)

theorem bc_by_thin_bij (p : PB a g f b) (hb : Thin b) (h : Function.Bijective b)
    (B : Box Y) : BC p.w B := by
  have bi : Function.Bijective a := by
    constructor
    · intro u v e
      exact p.pt_ext e (h.1 (by rw [← p.apply,← p.apply,e]))
    · intro y
      obtain ⟨v,q⟩ := h.2 (f y)
      obtain ⟨w,s,_⟩ := p.exists_pt y v q.symm
      exact ⟨w,s⟩
  have k : Cart (a ≫ f) (pb a (rev f B)) := by
    simpa using (cartR f B).comp (cart_id_bij (hb.bc p.flip) bi B)
  have r : Cart b (bcMap p.w B) := by
    rw [← (cartR g (pull a B)).comp_iff,bcMap_rev]
    exact k.rebase p.w
  exact r.isIso_thin hb h.1

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
