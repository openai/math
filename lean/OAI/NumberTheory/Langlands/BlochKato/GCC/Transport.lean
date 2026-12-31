module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Factory

/-! # Field slots as algebraic representations -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open LAG FRep Set

section Dense

variable {k : Type} [Field k]
variable {G H : Type*} [Group G] [Group H] [Coord k G]
variable {f : H →* G} (d : ZDense k (range f))
include d

lemma dense_hom {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic)
    (l : X →ₗ[k] Y)
    (h : ∀ σ v, l (X.ρ (f σ) v) = Y.ρ (f σ) (l v)) (g : G) (v : X) :
    l (X.ρ g v) = Y.ρ g (l v) := by
  apply (Module.finBasis k Y).ext_elem
  intro i
  let a := (Module.finBasis k Y).coord i
  exact congrFun (d.ext (hx v (a.comp l)) (hy (l v) a)
    (by rintro _ ⟨σ,rfl⟩; exact congrArg a (h σ v))) g

lemma dense_iso {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic) :
    (X.comp f).Iso (Y.comp f) ↔ X.Iso Y := by
  refine ⟨?_,fun i => i.comp _⟩
  rintro ⟨i⟩
  exact ⟨.mk i.toLinearEquiv fun g => LinearMap.ext
    (dense_hom d hx hy i.toLinearMap (i.isIntertwining _ _) g)⟩

lemma dense_extend [RegularGroup k G] {Y : FRep k G} (hy : Y.Algebraic)
    {X : FRep k H} (i : X.Embeds (Y.comp f)) :
    ∃ ρ : Representation k G X, (FRep.of ρ).Algebraic ∧ ∀ σ, ρ (f σ) = X.ρ σ := by
  obtain ⟨l,hl⟩ := i
  obtain ⟨q,hq⟩ := l.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hl)
  let a (g : G) := q ∘ₗ Y.ρ g ∘ₗ l.toLinearMap
  have ha (σ) : a (f σ) = X.ρ σ := by
    ext v
    have h : l (X.ρ σ v) = Y.ρ (f σ) (l v) := l.isIntertwining _ _ σ v
    show q (Y.ρ (f σ) (l v)) = _
    rw [← h]
    exact DFunLike.congr_fun hq _
  have r : Regular k a :=
    regular_linearMap_iff.mpr fun v m => hy (l v) (m.comp q)
  let ρ : Representation k G X := {
    toFun := a
    map_one' := by simpa using ha 1
    map_mul' := fun g h => congrFun
      ((d.prod d).ext (r.comp RegularMul.mul)
        ((r.comp regular_fst).mul_end (r.comp regular_snd)) (by
          rintro ⟨_,_⟩ ⟨⟨σ,rfl⟩,⟨τ,rfl⟩⟩
          change a (f σ * f τ) = a _ * a _
          rw [← map_mul,ha,ha,ha,map_mul]))
      (g,h) }
  exact ⟨ρ,algebraic_iff.mpr r,ha⟩

end Dense


open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


namespace Factory

variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
variable [GeoAPI] [IndGeomAPI]

abbrev view (s : Slot ι ℚ) : FRep ℂ (level ι e) :=
  (taut ℂ s.val).comp ((eye s).comp (level ι e).subtype)

omit [NumberField F] [IndGeomAPI] in
lemma view_algebraic (s : Slot ι ℚ) : (view e s).Algebraic :=
  (algebraic_taut _).comp _ ((regular_eye s).comp regular_subtype_val)

lemma exists_render (t : Slot ι F) :
    ∃ ρ : Representation ℂ (level ι e) t.val,
      (FRep.of ρ).Algebraic ∧ ∀ σ, ρ (east ι e σ) = t.val.ρ σ := by
  obtain ⟨s,i⟩ := t.embeds e
  exact dense_extend (east_dense ι e) (view_algebraic e s) i

/-- The unique extension of a field slot representation. -/
@[instance_reducible]
def render (t : Slot ι F) : FRep ℂ (level ι e) :=
  .of (exists_render e t).choose

lemma render_algebraic (t : Slot ι F) : (render e t).Algebraic :=
  (exists_render e t).choose_spec.1

lemma render_east (t : Slot ι F) (σ) :
    (render e t).ρ (east ι e σ) = t.val.ρ σ :=
  (exists_render e t).choose_spec.2 _

lemma render_comp (t : Slot ι F) :
    (render e t).comp (east ι e) = t.val :=
  congrArg FRep.of (MonoidHom.ext (render_east e t))

lemma render_hom (t : Slot ι F) (s : Slot ι ℚ)
    (f : t.val.Hom (s.val.galRes e)) (x : level ι e) (v : t.val) :
    f ((render e t).ρ x v) = (eye s x).val (f v) :=
  dense_hom (east_dense ι e) (render_algebraic e t) (view_algebraic e s) f.toLinearMap
    (fun σ v => by rw [render_east]; exact f.isIntertwining _ _ _ _) x v


/-! ## Extending the wall -/

variable {G : Type} [Group G] [TopologicalSpace G]

namespace Tour
variable [GalCompact G] (u : Tour ι G)

/-- A tour presenting the display. -/
def Exhibits (D : Display ι G) : Prop :=
  ∀ s g, eye s (u.enter g) = D.act s g

variable {u} {D : Display ι G}

def wall (h : u.Exhibits D) : Wall ι G where
  toDisplay := D
  mark s hs g := by
    rw [← h, ← u.project_enter]
    exact project_stamped _ s hs
  see e t := {
    toMonoidHom := (render e t).ρ.asGroupHom.comp (u.west e)
    continuous_toFun :=
      (algebraic_iff_asGroupHom.mp (render_algebraic e t)).continuous.comp
        (u.continuous_west e) }
  respect e t s f k v := by
    rw [← h]
    exact render_hom e t s f (u.west e k) v

variable {W : Wall ι G}

lemma Exhibits.see (h : u.Exhibits W.toDisplay) (t : Slot ι F) (k : KF G e) :
    (W.see e t k).val = (render e t).ρ (u.west e k) := by
  have j : W.see e t k = (wall h).see e t k := by
    apply Wall.see_eq
    exact fun _ => rfl
  exact congrArg Units.val j

lemma Exhibits.row (h : u.Exhibits W.toDisplay) (t : Slot ι F) :
    W.row e t = (render e t).comp (u.west e) :=
  congrArg FRep.of (MonoidHom.ext (h.see e t))

end Tour

variable [CompactAPI]

theorem exists_wall [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {D : Display ι G} (h : D.Framed .weighted) :
    ∃ (_ : GalCompact G) (W : Wall ι G), W.toDisplay = D := by
  obtain ⟨w,hw⟩ := exists_pass h
  let := w.compact
  let u : Tour ι G := ⟨w, fun _ => rfl⟩
  exact ⟨_,Tour.wall (show u.Exhibits D from hw),rfl⟩

omit [IndGeomAPI] in
lemma exists_tour [GalCompact G] {W : Wall ι G} (h : W.toDisplay.Framed .weighted) :
    ∃ u : Tour ι G, u.Exhibits W.toDisplay := by
  obtain ⟨w,hw⟩ := exists_pass h
  exact ⟨⟨w, fun g => (project_stamped _).unique (by
    intro s hs
    rw [hw]
    exact W.mark s hs g)⟩, hw⟩

