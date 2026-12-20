module
public import OAI.NumberTheory.BSD.AG.Space.OpenMap

/-!
# Gluing and local isomorphisms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {ι : Sort*} {X Y : Space}

/-- Pointwise functions which are locally morphisms are morphisms. -/
theorem hom_of_local (k : ∀ {R : LR}, X R → Y R)
    (h : ∀ p : Point X, ∃ U : Open X, p ∈ U ∧ ∃ f : Hom U.space Y,
      ∀ {R : LR} (x : U.space R), f x = k x.val) :
    ∃ f : Hom X Y, ∀ {R : LR} (x : X R), f x = k x := by
  refine ⟨⟨k,?_⟩,fun _ => rfl⟩
  intro A _ v hv
  apply Y.locality
  intro R i
  obtain ⟨U,hU,f,hf⟩ := h ((ofPlot hv).point ⟨R,i⟩)
  obtain ⟨s,hs,e⟩ := isOpen_point_iff.mp U.2 (ofPlot hv) ⟨R,i⟩ hU
  refine ⟨s,hs,?_⟩
  intro B _ j hj
  let g := U.lift ((ofPlot hv).comp (Spec.map j))
    (fun q => e ((Spec.map j).point q) (hj.map q.x))
  exact plot_iff.mpr ⟨f.comp g,funext fun _ => funext fun a => (hf (g a)).symm⟩

namespace Open


@[implicit_reducible] def infLeft (U V : Open X) : Hom (U ⊓ V).space U.space :=
  map inf_le_left

@[implicit_reducible] def infRight (U V : Open X) : Hom (U ⊓ V).space V.space :=
  map inf_le_right

end Open

namespace Hom
variable {U : ι → Open X}

theorem ext_of_cover (h : ∀ p : Point X, ∃ i, p ∈ U i)
    {f g : Hom X Y} (e : ∀ i, f.comp (U i).incl = g.comp (U i).incl) : f = g :=
  Hom.ext _ _ fun {R} x => by
    obtain ⟨i,hi⟩ := h ⟨R,x⟩
    exact Hom.congr_app (e i) (R := R) ⟨x,hi⟩

theorem exists_glue (h : ∀ p : Point X, ∃ i, p ∈ U i)
    (f : ∀ i, Hom (U i).space Y)
    (e : ∀ i j, (f i).comp (Open.infLeft _ _) = (f j).comp (Open.infRight _ _)) :
    ∃ g : Hom X Y, ∀ i, g.comp (U i).incl = f i := by
  choose c hc using h
  let k {R} (x : X R) : Y R := f (c ⟨R,x⟩) ⟨x,hc ⟨R,x⟩⟩
  have hk (i) {R} (x : (U i).space R) : f i x = k x.val :=
    Hom.congr_app (e i (c ⟨R,x.val⟩)) (R := R) ⟨x.val,x.property,hc _⟩

  obtain ⟨g,hg⟩ := hom_of_local k (fun p => ⟨U (c p),hc p,f _,hk _⟩)
  exact ⟨g,fun i => Hom.ext _ _ fun x => (hg x.val).trans (hk i x).symm⟩

theorem isIso_local {f : Hom X Y}
    (h : ∀ p : Point Y, ∃ U : Open Y, p ∈ U ∧ (f.restrict U).IsIso) :
    f.IsIso := by
  have unique {R} (y : Y R) : ∃! x, f x = y := by
    obtain ⟨U,hU,e⟩ := h ⟨R,y⟩
    obtain ⟨x,hx⟩ := e.surjective (R := R) ⟨y,hU⟩
    refine ⟨x.val,congrArg Subtype.val hx,?_⟩
    intro w hw
    change f w = y at hw
    subst y
    exact congrArg Subtype.val (e.injective (a₁ := ⟨w,hU⟩) hx.symm)
  let k {R} (y : Y R) := (unique y).exists.choose
  have hk {R} (y : Y R) : f (k y) = y := (unique y).exists.choose_spec
  obtain ⟨g,hg⟩ := hom_of_local k (fun p => by
    obtain ⟨U,hU,e⟩ := h p
    exact ⟨U,hU,(f.pre U).incl.comp e.inv,
      fun y => (unique y.val).unique (congrArg Subtype.val (e.apply_inv y)) (hk _)⟩)
  have hg' {R} (y : Y R) : f (g y) = y := by rw [hg,hk]
  exact ⟨g,Hom.ext _ _ (fun x => (unique (f x)).unique (hg' _) rfl),Hom.ext _ _ hg'⟩

end Hom

namespace O
variable {U : ι → Open X}

theorem ext_of_cover (h : ∀ p : Point X, ∃ i, p ∈ U i)
    {s t : O X} (e : ∀ i, (U i).incl.reg s = (U i).incl.reg t) : s = t :=
  O.ext (Val.ext _ _ fun {R} x => by
    obtain ⟨i,hi⟩ := h ⟨R,x⟩
    exact congrArg (fun a => a.val.app (R := R) ⟨x,hi⟩) (e i))

theorem exists_glue (h : ∀ p : Point X, ∃ i, p ∈ U i)
    (s : ∀ i, O (U i).space)
    (e : ∀ i j, (Open.infLeft _ _).reg (s i) = (Open.infRight _ _).reg (s j)) :
    ∃ t : O X, ∀ i, (U i).incl.reg t = s i := by
  choose c hc using h
  let k : Val X := .ofFun (fun {R} x => (s (c ⟨R,x⟩)).val ⟨x,hc ⟨R,x⟩⟩)
  have hk (i) : (U i).incl.val k = (s i).val :=
    Val.ext _ _ fun {R} x =>
      congrArg (fun a => a.val.app (R := R) ⟨x.val,hc _,x.property⟩) (e (c ⟨R,x.val⟩) i)
  exact ⟨⟨k,reg_iff_regAt.mpr fun p => ⟨U (c p),hc p,by rw [hk]; exact (s _).reg⟩⟩,
    fun i => O.ext (hk i)⟩

end O
end OAI.NumberTheory.BSD.AG
