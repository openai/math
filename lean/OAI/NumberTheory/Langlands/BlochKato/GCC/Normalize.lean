module
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Lit
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
import OAI.NumberTheory.Langlands.BlochKato.GCC.Display.Reweight
import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sequence
import OAI.NumberTheory.Langlands.FRep.Geo

/-! # Normalization and comparison -/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open scoped RoomTopology
open Window LAG GlobalLanglandsGroup GalCompact
attribute [local instance] withCircle

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}

variable [HasLoc K]
namespace Lit

open Langlands

variable {D : Wall ι G} (l : Lit K D)

def base : K →ₜ* G :=
  l.c.π.comp ⟨MonoidHom.inl _ _,continuous_id.prodMk continuous_const⟩
def ray : Circle →ₜ* G :=
  l.c.π.comp ⟨MonoidHom.inr _ _,continuous_const.prodMk continuous_id⟩

lemma base_gal k : gal G (l.base k) = gal K k := l.c.gal (k,1)
lemma ray_gal z : gal G (l.ray z) = 1 := (l.c.gal (1,z)).trans (map_one (gal K))

lemma central z g : Commute (l.ray z) g := by
  obtain ⟨⟨k,y⟩,rfl⟩ := l.c.surj g
  exact (show Commute ((1,z) : K × Circle) (k,y) from Prod.ext
    ((one_mul k).trans (mul_one k).symm) (mul_comm z y)).map l.c.π

lemma gen g : ∃ z k, g = l.ray z * l.base k := by
  obtain ⟨⟨k,z⟩,rfl⟩ := l.c.surj g
  exact ⟨z,k,(by simpa using! (map_mul l.c.π (1,z) (k,1)))⟩

lemma neg_base : l.ray (-1) ∈ l.base.range := by
  obtain ⟨k,h⟩ := l.neg
  have : l.ray (-1) * l.base k = 1 :=
    (map_mul l.c.π (1,-1) (k,1)).symm.trans (by simpa using h)
  exact ⟨k⁻¹,(map_inv ..).trans (eq_inv_of_mul_eq_one_left this).symm⟩

section
variable [GeoAPI]

lemma ray_gold z : (D.act (gold ι) (l.ray z)).val = ((z : ℂ)^2) • 1 := by
  have h := l.weight z (eligible_tate 1) _ (hasWeight_tateLine 1)
  rw [D.atQ (eligible_tate 1), neg_neg, mul_one] at h
  exact h

lemma base_gold k : D.act (gold ι) (l.base k) = 1 := by
  have h := l.dark k
  rw [D.atQ (eligible_tate 1)] at h
  exact Units.ext h

lemma ray_cyclo [IndGeomAPI] z s (hs : Cyclo s) :
    (D.act s (l.ray z)).val = ((z : ℂ)^2) • 1 := by
  obtain ⟨f,hf⟩ := (show s.val.Iso (gold ι).val from hs).embeds
  exact LinearMap.ext fun v => hf (by
    rw [D.output_natural f, l.ray_gold,LinearMap.smul_apply, LinearMap.smul_apply,map_smul]
    rfl)

lemma dark_range [CompactAPI] (g : G) : D.toDisplay.Dark g ↔ g ∈ l.base.range := by
  rw [Display.dark_iff l.framed g gold_cyclo]
  constructor
  · obtain ⟨z,k,rfl⟩ := l.gen g
    rw [map_mul,l.base_gold,mul_one]
    intro h
    refine l.base.range.mul_mem ?_ ⟨_,rfl⟩
    have : Nontrivial (gold ι).val := (gold ι).val.dim_pos_iff.mp (by
      change 0 < ((tateLine ℚ p 1).map _).dim
      rw [dim_map,tateLine,dim_line]; decide)
    have u : (z : ℂ)^2 = 1 :=
      smul_left_injective ℂ (show (1 : Module.End ℂ (gold ι).val) ≠ 0 from one_ne_zero)
        ((l.ray_gold z).symm.trans (by rw [h]; exact (one_smul ℂ _).symm))
    rcases sq_eq_one_iff.mp u with e|e
    · rw [show z = 1 from Subtype.ext e,map_one]; exact one_mem _
    · rw [show z = -1 from Subtype.ext e]; exact l.neg_base
  · rintro ⟨k,rfl⟩; exact l.base_gold _

end

def rim : Subgroup G := l.base.range

def hook : l.rim →ₜ* G := ⟨l.rim.subtype,continuous_subtype_val⟩

local instance rimGal : GalCompact l.rim where
  toCompactSpace := isCompact_iff_compactSpace.mp (isCompact_range l.base.continuous)
  projection := (gal G).comp l.hook
  projection_surjective := fun σ => by
    obtain ⟨k,rfl⟩ := gal_surjective K σ
    exact ⟨⟨_,k,rfl⟩,l.base_gal k⟩

def route : Cover K l.rim where
  π := l.base.codRestrict _ (fun k => ⟨_,rfl⟩)
  gal := l.base_gal
  surj := by rintro ⟨_,k,rfl⟩; exact ⟨k,rfl⟩

def fieldHook (e : ClosureHom ℚ F) : KF l.rim e →ₜ* KF G e :=
  (l.hook.comp (KF.subtype _ _)).codRestrict _
    (fun x => (mem_tab ..).mpr ((mem_tab e x.val).mp x.prop))

def bare : Wall ι l.rim where
  act s := (D.act s).comp l.hook
  separates _ h := Subtype.ext (D.separates _ h)
  mark s o x := D.mark s o x
  see e t := (D.see e t).comp (l.fieldHook e)
  respect e t s f k v := D.respect e t s f (l.fieldHook e k) v

variable [GeoAPI]

lemma row (e : ClosureHom ℚ F) {X} (x : Eligible X) :
    l.bare.label.row e X = (D.label.row e X).comp (l.fieldHook e).toMonoidHom := by
  rw [l.bare.label_row e x,D.label_row e x]
  rfl

lemma corresponds : Corresponds ι l.bare.label l.route := by
  intro _ _ _ e X x s
  rw [l.row e ⟨x,s⟩]
  exact l.curve e ⟨x,s⟩

variable [CompactAPI]

lemma bare_image {w : Window ι} {i : w.I} (hi : Cyclo (w.x i)) :
    (l.bare.toDisplay.pack w).range = (D.toDisplay.pack w).range ⊓ w.kernel i := by
  ext y
  constructor
  · rintro ⟨⟨g,h⟩,rfl⟩
    exact ⟨⟨g,rfl⟩, (l.dark_range g).mpr h _ hi⟩
  · rintro ⟨⟨g,rfl⟩,h⟩
    exact ⟨⟨g,(l.dark_range g).mp ((Display.dark_iff l.framed g hi).mpr h)⟩,rfl⟩

lemma bare_framed : l.bare.toDisplay.Framed .bare := by
  intro w hw
  obtain ⟨i,hi⟩ := hw.exists_cyclo
  rw [l.bare_image hi]
  exact (l.framed w hw).bare hi

lemma models (P : Folio ι .bare)
    (h : ∀ w hw, P.H w hw ≤ (D.toDisplay.pack w).range) :
    l.bare.toDisplay.Models P := by
  intro w hw
  obtain ⟨i,hi⟩ := hw.exists_cyclo
  have p := P.form w hw
  refine (p.eq_of_ge (l.bare_framed w hw).1 ?_)
  rw [l.bare_image hi]
  refine le_inf (h _ _) (p.le.trans ?_)
  rw [host_bare hi]; exact inf_le_right

variable [IndGeomAPI]

lemma restored : Restored l.bare := by
  refine ⟨G,_,_,_,D,l.hook,l.ray,l.framed,fun _ _ => rfl,
    Subtype.val_injective,?_,l.central,?_,l.ray_cyclo,
    fun z X x s => l.weight z ⟨x,s⟩⟩
  · intro g
    refine Iff.trans ?_ (l.dark_range g).symm
    exact ⟨by rintro ⟨⟨_,m⟩,rfl⟩; exact m, fun m => ⟨⟨_,m⟩,rfl⟩⟩
  · intro g
    obtain ⟨z,k,rfl⟩ := l.gen g
    exact ⟨z,l.route.π k,rfl⟩

lemma simple (e : ClosureHom ℚ F) (X) (x : Eligible X) (s : X.Simple) :
    ((D.label.row e X).comp (l.fieldHook e).toMonoidHom).Simple := by
  let V := D.label.row e X
  have v : V.Simple := (D.play l.framed).simple e x s
  refine (simple_iff _).mpr ⟨v.dim_pos,fun S => ?_⟩
  let U : Submodule ℂ V := S.toSubmodule
  have inv (y : KF G e) (w : V) (hw : w ∈ U) : V.ρ y w ∈ U := by
    rcases y with ⟨y,hy⟩
    obtain ⟨z,k,rfl⟩ := l.gen y
    let t : KF G e := ⟨l.ray z,(mem_tab ..).mpr (by rw [l.ray_gal]; exact e.range.one_mem)⟩
    let r : KF l.rim e := ⟨l.route.π k,(mem_tab ..).mpr (by
      rw [l.route.gal]
      rwa [mem_tab,map_mul,l.ray_gal,l.base_gal,one_mul] at hy)⟩
    obtain ⟨u,h⟩ := v.exists_smul_of_commutes (V.ρ t)
      (fun g => (show Commute t g from Subtype.ext (l.central z g.val)).map V.ρ)
    change V.ρ (t * l.fieldHook e r) w ∈ U
    rw [map_mul,h]
    exact U.smul_mem u (S.apply_mem_toSubmodule r hw)
  let T : V.Subrep := ⟨U, fun y w => inv y w⟩
  rcases v.eq_bot_or_top T with h|h
  · exact Or.inl (SetLike.coe_injective (congrArg (fun x : V.Subrep => SetLike.coe x) h))
  · exact Or.inr (SetLike.coe_injective (congrArg (fun x : V.Subrep => SetLike.coe x) h))

lemma full : Full l.bare.label where
  simple e _ x s := by
    have u := Eligible.of_simple x s
    rw [l.row e u]
    exact ⟨((D.play l.framed).continuous e u).comp _ (l.fieldHook e).continuous,
      l.simple e _ u s⟩
  exists_iso e _ c s := by
    obtain ⟨X,x,s,i⟩ := (D.play l.framed).exists_pull e (l.fieldHook e)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : KF G e => x.val) h)))
      (l.simple e) _ c s
    exact ⟨X,x.1,s,by rwa [l.row e x]⟩

lemma kernel : CurveKernel ι l.route := by
  intro k
  let e := ClosureHom.id ℚ
  let y := (KF.rational K e).symm k
  constructor
  · intro h X x s
    have i := l.corresponds e X x s.semisimple
    apply trivial_on i.symm.embeds
    change (l.bare.label.row e X).ρ (l.route.map e y) = 1
    rw [show l.route.map e y = 1 from Subtype.ext h,map_one]
  intro h
  have a := D.play l.framed
  let g := l.c.map e (fieldIn K e y)
  apply Subtype.ext
  change g.val = 1
  apply a.inj
  intro X x
  change (D.label.row e X).ρ g = 1
  induction x using Eligible.recOn with
  | simple _ x s => exact trivial_on (l.curve e x).embeds (h _ x.1 s)
  | iso _ _ x i ih => exact trivial_on (a.iso e x i).symm.embeds ih
  | zero => exact trivial_on (a.zero e).embeds (by ext; exact Subsingleton.elim _ _)
  | prod X Y x y i j =>
    apply trivial_on (a.prod e x y).embeds
    refine LinearMap.ext (fun v => Prod.ext ?_ ?_)
    · exact DFunLike.congr_fun i v.1
    · exact DFunLike.congr_fun j v.2

end Lit

variable [GeoAPI] [IndGeomAPI] [CompactAPI]
variable [ComponentArtin K] [SecondCountableTopology K]

attribute [local instance] Lit.rimGal

public theorem normalize (f : Focus ι) (s : Supply K ι) :
    CompactComparison K ι := by
  have en : Enumerated ι := by
    obtain ⟨_,a,-⟩ := s
    exact a.enumerated
  have model (Q : Folio ι .weighted) :
      ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : GalCompact L)
        (_ : SecondCountableTopology L) (D : Wall ι L),
        D.toDisplay.Models Q ∧ Nonempty (Lit K D) := by
    obtain ⟨_,_,_,_,_,_,_,_,m⟩ := en.model Q
    obtain ⟨_,D,rfl⟩ := Factory.exists_wall m.framed
    exact ⟨_,_,_,_,inferInstance,D,m,lights f s m.framed⟩
  obtain ⟨Q⟩ := en.folio
  obtain ⟨_,_,_,_,_,D,-,⟨l⟩⟩ := model Q
  refine ⟨⟨l.bare.toDisplay.toFolio l.bare_framed⟩,fun P => ?_⟩
  obtain ⟨W,h⟩ := Display.restore_folio l.framed l.ray l.central (fun g => by
    obtain ⟨z,k,rfl⟩ := l.gen g
    exact ⟨z,_,(l.dark_range _).mpr ⟨k,rfl⟩,rfl⟩) P
  obtain ⟨_,_,_,_,_,_,m,⟨e⟩⟩ := model W
  exact ⟨_,_,_,_,e.bare,e.models P (fun w hw => (h w hw).trans_eq (m w hw).symm),
    e.restored,e.route.component,Topology.IsEmbedding.subtypeVal.secondCountableTopology,
    e.full,e.route,e.corresponds,e.kernel⟩
