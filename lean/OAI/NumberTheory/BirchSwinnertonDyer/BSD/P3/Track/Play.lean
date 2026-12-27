module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage.Step
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Dress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Final

/-! Assembly: convergence, recovery and frame check. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Selvage
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C A : Type*} [Category* C] [Preadditive C]
variable [Category* A] [Abelian A] [LengthInf A]

variable {p : Nat.Primes} {b : ℝ}

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

-- Two image helpers. Compare `P2.Widen.push_inc` and `P2.Widen.inc_add` (not imported here).

omit [LengthInf A] in
lemma inc_back {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (F : T ⥤ A) (d) (q x : Cut T) :
    (incImage F (d-q.val) x).push (F.map (backStep d q)) = incImage F d (q+x) := by
  unfold incImage
  let e : d - q.val - x.val ≅ d - (q+x).val := eqToIso (sub_sub ..)
  rw [← push_comp, ← F.map_comp,
      show backStep (d-q.val) x ≫ backStep d q = e.hom ≫ backStep d (q+x)
        from Subsingleton.elim ..,
      F.map_comp,push_comp,push_top,image_eq_top_iff.mpr inferInstance]

omit [LengthInf A] in
lemma meet_inc {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {F : T ⥤ A} {x y : Cut T} (c : CartSq F x y) (d) :
    incImage F d x ⊓ incImage F d y = incImage F d (x+y) := by
  rw [← inc_back]; unfold incImage
  have h : d - x.val - y.val + x.val = d - y.val := by abel
  let f : d-x.val-y.val ⟶ d-y.val := homOfLE (by
    rw [← h]; exact le_add_of_nonneg_right x.property)
  have u := c.at' h (sub_add_cancel ..) (sub_add_cancel ..)
    f (backStep _ y) (backStep d y) (backStep d x)
  rw [← push_inf_pull, ← push_pull_of_isPullback u,pull_top,top_inf_eq]

section
variable [HasColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]

/-- At each requested root twist we get a recovered sheaf with the frame and guard rules,
having the decreases K in an ordinary ambient. -/
structure Model (F : Screen p I (LengthInf.Fin A)) (D : Root I)
    (Y : Sh I (Fine p I) A) : Prop where
  anchored : ∃ U, Anchor F Y U D
  dressed : Dressed F Y
  frame : IsFrame 0 0 FrameRule (RΓ Y)
  guard {x y g} : CanRule F.b x y g → IsGuard (RΓ Y) [x,y] g

variable {F : Screen p I (LengthInf.Fin A)} {D : Root I}
    {Y : Sh I (Fine p I) A} {x y g q : Cut (Fine p I)}
    (m : Model F D Y)
include m

lemma Model.residue (q : Cut (Fine p I)) :
    ∃ d, shape d = shapeZ D - shape q.val ∧
      ∃ f : (Γ Y).obj d ⟶ Tray.fold.obj (F.V.obj D), Mono f ∧
        ∀ a, (incImage (Γ Y) d a).push f = fmap Tray.fold (F.K D (q+a)) := by
  obtain ⟨U,hU⟩ := m.anchored
  obtain ⟨e,E⟩ := hU.here
  have := m.frame.mono_Γ m.dressed.sh (backStep (zoom p U) q)
  refine ⟨zoom p U-q.val, by rw [map_sub,shape_zoom,hU.shape],
    (Γ Y).map (backStep (zoom p U) q) ≫ e.hom, inferInstance, fun a => ?_⟩
  rw [push_comp,inc_back,incImage_eq,← image_comp]
  exact E _

lemma Model.meet (h : Screen.Seesaw x y) :
    F.K D (q+x) ⊓ F.K D (q+y) = F.K D (q+x+y) := by
  obtain ⟨d,-,f,hf,e⟩ := m.residue q
  have c : CartSq (Γ Y) x y := by
    cases h with
    | contact h => exact (m.frame.cartSq m.dressed.sh h).sections
    | unary i h => exact (m.dressed.sh.cartSq (SlotAcyclic.nonneg (m.frame.cr i h))).sections
  apply fmap_injective Tray.fold
  rw [add_assoc,fmap_inf,← e,← e,← e,← push_inf,meet_inc c]

lemma Model.incidence (guard : IsGuard (RΓ Y) [x,y] g)
    (h : Fits (shapeZ D - shape (q+x+y).val)) :
    F.K D (q+g) ≤ F.K D (q+x) ⊔ F.K D (q+y) := by
  obtain ⟨d,hd,f,hf,e⟩ := m.residue q
  have hs : Fits (shape (d-x.val-y.val)) := by
    simpa only [Nonneg.coe_add,map_sub,map_add,hd,← sub_sub] using h
  have hw := (Twist.Null.wide_iff (D := d-x.val-y.val) hs.null).mpr hs.nn
  have hv : IsZero (((RΓ Y).obj (d-x.val-y.val)).homology (0+1)) :=
    (inZero_iff _).mp (m.frame.toInertia.inZero hw) 1 (by decide)
  let e₀ : cohom (RΓ Y) 0 ≅ Γ Y := ΓzeroIso Y
  have hi := push_mono (e₀.hom.app d) (guard.incidence _ 0 hv)
  rw [push_sup,incImage_push_eq,incImage_push_eq,incImage_push_eq] at hi
  rw [← fmap_le_fmap_iff Tray.fold, fmap_sup,← e,← e,← e,← push_sup]
  exact push_mono _ hi

omit m in
lemma model_valid [F.Laced] (models : ∀ D, ∃ Y, Model F D Y)
    (size_eq : ∀ D (q : Cut (Fine p I)), Fits (shapeZ D - shape q.val) →
      size (F.K D q) = vol F.scale (shapeZ D - shape q.val)) :
    F.Valid where
  K_size {D q} := size_eq D q
  toLaced := inferInstance
  K_meet D q {_ _} h := (models D).choose_spec.meet h
  K_incidence {D _ _ _ _} g := (models D).choose_spec.incidence ((models D).choose_spec.guard g)
  K_binary_span {D q} i u v ha h e := by
    obtain ⟨Y,m⟩ := models D
    refine le_antisymm (sup_le (F.K_anti le_self_add) (F.K_anti le_self_add)) ?_
    conv_lhs => rw [← add_zero q]
    refine m.incidence (SlotAcyclic.guard (m.frame.cr i ha) 0) ?_
    simp only [Nonneg.coe_add,map_add,coe_unaryCut,shape_unary]
    rw [add_assoc,← map_add,e,← sub_sub]
    exact h.sub_bar le_rfl

end

variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}

namespace Stage
variable (h : Stage b X r c P a)
include h
variable [Length.Complete (LengthInf.Fin A)]
variable [HasColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]

public theorem valid (F : Reel p b X) : (h.tray F).E.Valid := by
  have := h.laced F
  refine model_valid ?_ (fun _ _ => h.K_rect F)
  obtain ⟨E,panel,hr,hw⟩ := h.supply F
  intro D
  obtain ⟨Y,U,hu,d,hl⟩ := exists_dressed (h.tray F).E E (fun n => (panel n).some)
    (fun _ B => (h.fund p).toWallet.retract (hr B).some) D
  obtain ⟨fr,g⟩ := h.trial hr hw hl
  exact ⟨_,⟨U,hu⟩,d,fr,g _ _ _⟩

public theorem plays [IsIdempotentComplete C] [HasFiniteBiproducts C] (p) :
    Plays p b X r (c*b) P where
  finite := h.finite _
  passive := h.passive _
  clean F := by
    have := h.valid F
    exact h.clean_of_valid F
  near := h.near p

end Stage
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
