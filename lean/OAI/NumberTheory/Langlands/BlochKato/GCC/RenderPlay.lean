module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Transport
import OAI.NumberTheory.Langlands.FRep.FRepConjMap
import OAI.NumberTheory.Langlands.FRep.OpenKer.IndOpenKer
import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.WedgeByVector
import OAI.NumberTheory.Langlands.FRep.ExteriorScalar
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-! # The λ-semiring of a weighted wall -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open Factory FRep LAG
variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
variable {E : Type} [Field E] [NumberField E]
variable [GeoAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]


namespace Factory.Tour
variable {e} {e' : ClosureHom ℚ E} (u : Tour ι G) (a : MotionArc G e e')

def move : level ι e' →* level ι e :=
  ((MulAut.conj (u.enter a.k)).toMonoidHom.comp (level ι e').subtype).codRestrict _
    fun x => by
      obtain ⟨σ,hσ⟩ := (level_mem _).mp x.property
      refine (level_mem _).mpr ⟨a.f.galMap σ, ?_⟩
      show _ = project ι (u.enter a.k * x.val * (u.enter a.k)⁻¹)
      rw [map_mul,map_mul,map_inv,u.project_enter,a.gal_conjugate,hσ]

omit [NumberField F] [NumberField E] in
lemma regular_move : Regular ℂ (u.move a) :=
  regular_subtype_iff.mpr ((regular_const.mul regular_subtype_val).mul regular_const)

lemma move_west (k : KF G e') :
    u.move a (u.west _ k) = u.west _ (a.mapK k) := by
  apply Subtype.ext
  show u.enter a.k * u.enter k * (u.enter a.k)⁻¹ = u.enter (a.mapK k)
  rw [MotionArc.coe_mapK,map_mul,map_mul,map_inv]

/-- Change of basis over the same Artin projection. -/
def shift : level ι e :=
  ⟨u.enter a.k * (incline ι (GalCompact.gal G a.k))⁻¹, (level_mem e).mpr ⟨1, by
    rw [map_mul,map_inv,project_incline,u.project_enter,map_one,mul_inv_cancel]⟩⟩

omit [NumberField F] [NumberField E] in
lemma move_east (σ : AbsGal E) :
    u.shift a * east ι e (a.f.galMap σ) = u.move a (east ι e' σ) * u.shift a := by
  apply Subtype.ext
  show u.enter a.k * (incline ι (GalCompact.gal G a.k))⁻¹ *
      incline ι (e.galMap (a.f.galMap σ)) =
    u.enter a.k * incline ι (e'.galMap σ) * (u.enter a.k)⁻¹ *
      (u.enter a.k * (incline ι (GalCompact.gal G a.k))⁻¹)
  rw [a.gal_conjugate,map_mul,map_mul,map_inv]
  simp [mul_assoc]

omit [NumberField F] [NumberField E] in
lemma move_incl (f : ClosureHom F E) (h : f.comp e = e') (σ : AbsGal E) :
    u.move (.incl G f h) (east ι e' σ) = east ι e (f.galMap σ) := by
  have s : u.shift (.incl G f h) = 1 := Subtype.ext (by simp [shift])
  simpa [s] using (u.move_east (.incl G f h) σ).symm

end Factory.Tour

omit [PeriodRings] [GeoAPI] in
lemma alg_exterior {k : Type} [Field k] {H : Type*} [Group H] [Coord k H]
    {Y : FRep k H} (h : Y.Algebraic) (n : ℕ) : (Y.exterior n).Algebraic := by
  induction n with
  | zero => exact Y.exterior_zero.algebraic_iff.mpr algebraic_one
  | succ n ih => exact (h.tensor ih).of_surjective _ (Y.wedge_surjective n)

namespace Wall

lemma see_artin (D : Wall ι G) (t : Slot ι F) (o : t.val.OpenKer) (k : KF G e) :
    (D.see e t k).val = t.val.ρ (KF.gal G e k) := by
  have op : IsOpenMap e.galMap :=
    (Topology.IsOpenEmbedding.mk
      ((e.galMap.continuous.isClosedEmbedding (e.injective_galMap e.finite)).isEmbedding)
      (e.isOpen_range e.finite)).isOpenMap
  have art : (t.val.galInd e).OpenKer := o.ind _ op
  let s : Slot ι ℚ := ⟨_,original_of_openKer art⟩
  obtain ⟨f,hf⟩ : t.val.Embeds (s.val.galRes e) :=
    t.val.embeds_ind_comp (e.injective_galMap e.finite)
  ext v
  apply hf
  rw [D.respect,D.mark s art,← KF.galMap_gal]
  exact (f.isIntertwining _ _ _ _).symm

variable [IndGeomAPI] {D : Wall ι G} {u : Tour ι G}
    (h : u.Exhibits D.toDisplay)
include h

lemma row_iso (s t : Slot ι F) :
    (D.row e s).Iso (D.row e t) ↔ s.val.Iso t.val := by
  rw [h.row,h.row,dense_iso (u.west_dense e) (render_algebraic _ _) (render_algebraic _ _),
    ← dense_iso (east_dense ι e) (render_algebraic _ _) (render_algebraic _ _),
    render_comp,render_comp]

variable {X : FRep (QpBar p) (AbsGal F)}

lemma label_comp (x : Eligible X) :
    D.label.row e X = (render e (slot ι X x)).comp (u.west e) := by
  rw [D.label_row _ x,h.row]

lemma label_compare (x : Eligible X) {Y : FRep ℂ (level ι e)} (y : Y.Algebraic)
    (eq : (X.map ι.toRingHom).Iso (Y.comp (east ι e))) :
    (D.label.row e X).Iso (Y.comp (u.west e)) := by
  rw [label_comp e h x]
  refine Iso.comp _ ((dense_iso (east_dense ι e) (render_algebraic _ _) y).mp ?_)
  rw [render_comp]
  exact eq


lemma label_arc (x : Eligible X) {e' : ClosureHom ℚ E} (a : MotionArc G e e') :
    (D.label.row e' (X.galRes a.f)).Iso
      ((D.label.row e X).comp a.mapK.toMonoidHom) := by
  let Y := render e (slot ι X x)
  have r : (Y.comp (u.move a)).Algebraic :=
    (render_algebraic _ _).comp _ (u.regular_move a)
  have eastEq : X.map ι.toRingHom = Y.comp (east ι e) :=
    (render_comp e (slot ι X x)).symm
  have westEq : (D.label.row e X).comp a.mapK.toMonoidHom =
      (Y.comp (u.move a)).comp (u.west e') := by
    rw [label_comp e h x]
    have m : (u.west e).comp a.mapK.toMonoidHom = (u.move a).comp (u.west e') :=
      MonoidHom.ext fun k => (u.move_west a k).symm
    exact congrArg Y.comp m
  rw [westEq]
  apply label_compare e' h (x.galRes _) r
  rw [FRep.galRes,FRep.map_comp,eastEq]
  exact ⟨Y.conjMapEquiv ((east ι e).comp _) ((u.move a).comp (east ι e')) _ (u.move_east a)⟩

lemma accurate : Accurate ι D.label where
  dim e X x := by rw [D.label_row e x]; exact X.dim_map _
  continuous e X x := by
    rw [label_comp e h x]
    intro v p
    exact (render_algebraic e (slot ι X x) v p).continuous.comp (u.continuous_west e)
  simple e X x s := by
    rw [label_comp e h x,
      (render_algebraic _ _).simple_comp_iff (u.west_dense e),
      ← (render_algebraic _ _).simple_comp_iff (east_dense ι e),render_comp]
    exact s.map _
  iso_iff e X Y x y := by
    rw [D.label_row e x,D.label_row e y,row_iso e h]
    change ((X.map ι.toRingHom).Iso _) ↔ _
    exact ⟨fun i => (round_trip X ι).symm.trans ((i.map _).trans (round_trip Y ι)),
      fun i => i.map _⟩
  prod e X Y x y := by
    rw [label_comp e h x,label_comp e h y,← comp_prod]
    apply label_compare e h (x.prod y)
      ((render_algebraic _ _).prod (render_algebraic _ _))
    rw [comp_prod,render_comp,render_comp]
    exact map_prod_iso ..
  tensor e X Y x y := by
    rw [label_comp e h x,label_comp e h y,← comp_tensor]
    apply label_compare e h (x.tensor y)
      ((render_algebraic _ _).tensor (render_algebraic _ _))
    rw [comp_tensor,render_comp,render_comp]
    exact map_tensor_iso ..
  dual e X x := by
    rw [label_comp e h x,← comp_dual]
    apply label_compare e h x.dual (render_algebraic _ _).dual
    rw [comp_dual,render_comp]
    exact map_dual_iso ..
  exterior e X x n := by
    rw [label_comp e h x]
    refine label_compare e h (x.exterior n)
      (alg_exterior (render_algebraic e (slot ι X x)) n) ?_
    change FRep.Iso _ (((render e (slot ι X x)).comp _).exterior n)
    rw [render_comp]
    exact (X.exterior_map ..).symm
  mark e X x o := by
    rw [D.label_row e x]
    refine (show D.row e (slot ι X x) = (X.map _).comp (KF.gal G e).toMonoidHom
      from congrArg FRep.of (MonoidHom.ext (see_artin e D (slot ι X x) (o.map _)))) ▸ Iso.refl _
  arc x _ _ _ _ a := label_arc _ h x a

omit h

variable (D)

/-- Even without weighting, field slots respect any intertwiner. -/
lemma natural {s t : Slot ι F} (f : s.val.Hom t.val)
    (k : KF G e) (v : s.val) :
    f ((D.see e s k).val v) = (D.see e t k).val (f v) := by
  obtain ⟨r,g,i⟩ := t.embeds e
  apply i
  rw [D.respect]
  exact D.respect e s r (g.comp f) k v

lemma output_natural {s t : Slot ι ℚ} (f : s.val.Hom t.val)
    (g : G) (v : s.val) :
    f ((D.act s g).val v) = (D.act t g).val (f v) := by
  let k : KF G (.id ℚ) := ⟨g,(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
  have h := D.natural (.id ℚ) f k v
  rw [see_self,see_self] at h
  exact h

lemma separates_label : Separates D.label where
  inj g q := by
    apply D.separates
    intro s
    obtain ⟨X,x,⟨f⟩⟩ := original_iff.mp s.property
    have a := q X x
    rw [D.atQ x] at a
    have i (v : X.map ι.toRingHom) : (D.act s g).val (f v) = f v := by
      refine (D.output_natural (s := slot ι X x) f.toIntertwiningMap g v).symm.trans ?_
      change f ((D.output (slot ι X x)).ρ g v) = _
      rw [a]; rfl
    ext v
    obtain ⟨v,rfl⟩ := f.surjective v
    exact i v

variable [CompactAPI]

theorem play (m : D.toDisplay.Framed .weighted) : Play ι D.label := by
  obtain ⟨_,h⟩ := exists_tour m
  exact ⟨accurate h,D.separates_label⟩

end Wall
