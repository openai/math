module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Window.Forms
public import OAI.NumberTheory.Langlands.BlochKato.GCC.WallProps

/-! # The whole pro-monodromy group -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open LAG Set

namespace Factory

variable (ι)

abbrev Hall := (s : Slot ι ℚ) → Box s

def global : AbsGal ℚ →* Hall ι :=
  MonoidHom.pi fun s => s.1.ρ.toHomUnits

def bank : Subgroup (Hall ι) :=
  zClosureGroup ℂ (global ι).range

def incline : AbsGal ℚ →* bank ι :=
  (global ι).codRestrict _ fun σ => subset_zClosure ⟨σ,rfl⟩

lemma incline_dense : ZDense ℂ (range (incline ι)) := by
  rw [zDense_subtype_iff, ← range_comp]
  exact subset_rfl

variable {ι}

def slice (w : Window ι) (x : Hall ι) : w.Room :=
  fun i => x (w.x i)

lemma regular_slice (w : Window ι) : Regular ℂ (slice w) :=
  regular_pi fun _ => regular_apply _

variable [GeoAPI]

/-- Each coordinate comes from one good window. -/
lemma localized {f : Hall ι → ℂ} (hf : Regular ℂ f) :
    ∃ w : Window ι, w.Good ∧ ∃ p : w.Room → ℂ, Regular ℂ p ∧ f = p ∘ slice w := by
  obtain ⟨t,ht⟩ := nonempty_good (ι := ι)
  have l (w v : Window ι) :
      Regular ℂ (fun x : (w.sum v).Room => (fun i => x (.inl i) : w.Room)) :=
    regular_pi fun _ => regular_apply _
  have r (w v : Window ι) :
      Regular ℂ (fun x : (w.sum v).Room => (fun i => x (.inr i) : v.Room)) :=
    regular_pi fun _ => regular_apply _
  let A : Subalgebra ℂ (Hall ι → ℂ) := {
    carrier := {f | ∃ w : Window ι, w.Good ∧ ∃ p : w.Room → ℂ, Regular ℂ p ∧ f = p ∘ slice w}
    algebraMap_mem' := fun c => ⟨_,ht,fun _ => c,regular_const,rfl⟩
    add_mem' := by
      rintro _ _ ⟨w,h,_,a,rfl⟩ ⟨v,-,_,b,rfl⟩
      exact ⟨_,h.left v,_,(a.comp (l w v)).add (b.comp (r w v)), rfl⟩
    mul_mem' := by
      rintro _ _ ⟨w,h,_,a,rfl⟩ ⟨v,-,_,b,rfl⟩
      exact ⟨_,h.left v,_,(a.comp (l w v)).mul (b.comp (r w v)), rfl⟩ }
  suffices coord ℂ (Hall ι) ≤ A from this (regular_iff_mem.mp hf)
  apply iSup_le
  rintro s _ ⟨p,hp,rfl⟩
  have d : Regular ℂ (fun x : (t.sum (single s)).Room => x (.inr ())) :=
    regular_apply _
  exact ⟨_,ht.left (single s),_,(regular_iff_mem.mpr hp).comp d, rfl⟩


lemma slice_ext {s t : Set (Hall ι)}
    (h : ∀ w : Window ι, w.Good →
      zClosure ℂ (slice w '' s) = zClosure ℂ (slice w '' t)) :
    zClosure ℂ s = zClosure ℂ t := by
  suffices ∀ a b : Set (Hall ι),
      (∀ w : Window ι, w.Good → zClosure ℂ (slice w '' a) = zClosure ℂ (slice w '' b)) →
      zClosure ℂ a ⊆ zClosure ℂ b from
    Subset.antisymm (this s t h) (this t s fun w hw => (h w hw).symm)
  intro a b eq
  refine zClosure_minimal ?_ zClosed_zClosure
  intro x hx p hp hz
  obtain ⟨w,hw,r,hr,rfl⟩ := localized (regular_iff_mem.mpr hp)
  have d : slice w x ∈ zClosure ℂ (slice w '' b) := by
    rw [← eq w hw]; exact subset_zClosure ⟨x,hx,rfl⟩
  exact mem_zClosure_iff.mp d r hr (by rintro _ ⟨z,hz',rfl⟩; exact hz _ hz')


variable {G : Type} [Group G] [TopologicalSpace G]

lemma displayClosure [CompactAPI] {D : Display ι G} (h : D.Framed .weighted) :
    zClosure ℂ (range D.matrices) = (bank ι : Set (Hall ι)) := by
  change _ = zClosure ℂ (range (global ι))
  apply slice_ext
  intro w hw
  rw [← range_comp, ← range_comp]
  exact (h w hw).closure

/-- Representation on a slot. -/
abbrev eye (s : Slot ι ℚ) : bank ι →* Box s :=
  (Pi.evalMonoidHom _ s).comp (bank ι).subtype

omit [GeoAPI] in
lemma regular_eye (s : Slot ι ℚ) : Regular ℂ (eye s) :=
  (regular_apply s).comp regular_subtype_val


/-- A compact presentation: a Zariski-dense continuous homomorphism. -/
structure Pass (ι : QpBar p ≃+* ℂ) (G : Type) [Group G] [TopologicalSpace G] where
  enter : G →ₜ* bank ι
  dense : ZDense ℂ (range enter)

lemma exists_pass [CompactAPI] {D : Display ι G} (h : D.Framed .weighted) :
    ∃ u : Pass ι G, ∀ s g, eye s (u.enter g) = D.act s g := by
  let f := MonoidHom.pi fun s => (D.act s).toMonoidHom
  have d := displayClosure h
  have m (g : G) : f g ∈ bank ι := by
    show f g ∈ (bank ι : Set (Hall ι))
    rw [← d]; exact subset_zClosure ⟨g,rfl⟩
  let e : G →ₜ* bank ι := {
    toMonoidHom := f.codRestrict _ m
    continuous_toFun := (continuous_pi fun s => (D.act s).continuous).subtype_mk _ }
  refine ⟨⟨e,?_⟩,fun _ _ => rfl⟩
  rw [zDense_subtype_iff, ← range_comp]
  exact subset_of_eq d.symm

/-! ## Artin projection -/

def Stamped (x : bank ι) (σ : AbsGal ℚ) : Prop :=
  ∀ s : Slot ι ℚ, s.1.OpenKer → (eye s x).val = s.1.ρ σ

omit [GeoAPI] in
lemma closed_stamp {t : Set (AbsGal ℚ)} (h : IsCompact t) :
    ZClosed ℂ {x : bank ι | ∃ σ ∈ t, Stamped x σ} := by
  intro x hx
  let I := {s : Slot ι ℚ // s.1.OpenKer}
  let u (i : I) := {σ | (eye i.val x).val = i.val.val.ρ σ}
  suffices (t ∩ ⋂ i, u i).Nonempty by
    obtain ⟨σ,hσ,hu⟩ := this
    exact ⟨σ,hσ,fun s hs => mem_iInter.mp hu ⟨s,hs⟩⟩
  apply h.inter_iInter_nonempty
  · intro i
    apply isClosed_eq continuous_const
    apply continuous_iff_continuousAt.mpr
    intro σ
    exact continuousAt_const.congr (Filter.EventuallyEq.symm (i.property.eventually_eq σ))
  intro J
  let s (j : J) := j.val.val
  let f σ j := (s j).1.ρ σ
  have fin : (f '' t).Finite :=
    (Set.Finite.pi' fun j : J => j.val.property.finite_image h).subset
      (by rintro _ ⟨σ,hσ,rfl⟩ j; exact ⟨σ,hσ,rfl⟩)
  have rg : Regular ℂ (fun y => fun j => (eye (s j) y).val) :=
    regular_pi fun j => (regular_eye (s j)).units_val
  have : (fun j => (eye (s j) x).val) ∈ f '' t := by
    apply zClosed_finite (k := ℂ) fin
    refine rg.mapsTo_zClosure ?_ hx
    rintro y ⟨σ,hσ,r⟩
    exact ⟨σ,hσ,funext fun j => (r (s j) j.val.property).symm⟩
  obtain ⟨σ,hσ,r⟩ := this
  exact ⟨_,hσ, mem_iInter₂.mpr fun j hj => congrFun r.symm ⟨j,hj⟩⟩

omit [GeoAPI] in
lemma stamped_exists (x : bank ι) : ∃ σ, Stamped x σ := by
  obtain ⟨σ,-,h⟩ := zClosure_minimal
    (by rintro _ ⟨σ,rfl⟩; exact ⟨σ, trivial, fun _ _ => rfl⟩)
    (closed_stamp isCompact_univ)
    ((incline_dense ι).mem_zClosure x)
  exact ⟨σ,h⟩

lemma Stamped.unique {x : bank ι} {σ τ} (h : Stamped x σ) (j : Stamped x τ) : σ = τ := by
  apply artin_separate ℂ
  intro X hX
  let s : Slot ι ℚ := ⟨X, original_of_openKer hX⟩
  exact (h s hX).symm.trans (j s hX)

variable (ι) in
def project : bank ι →* AbsGal ℚ where
  toFun x := (stamped_exists x).choose
  map_one' := (stamped_exists (1 : bank ι)).choose_spec.unique (by intro s _; simp)
  map_mul' x y := (stamped_exists _).choose_spec.unique (by
    intro s h
    rw [map_mul, map_mul, Units.val_mul, (stamped_exists x).choose_spec s h,
      (stamped_exists y).choose_spec s h])

lemma project_stamped (x : bank ι) : Stamped x (project ι x) :=
  (stamped_exists _).choose_spec

lemma project_incline (σ) : project ι (incline ι σ) = σ :=
  (project_stamped _).unique (fun _ _ => rfl)

variable (ι) in
lemma project_zClosed {t : Set (AbsGal ℚ)} (h : IsClosed t) :
    ZClosed ℂ (project ι ⁻¹' t) := by
  have e : project ι ⁻¹' t = {x | ∃ σ ∈ t, Stamped x σ} := by
    ext x
    exact ⟨fun hx => ⟨_,hx,project_stamped x⟩, fun ⟨σ,hσ,j⟩ =>
      show _ ∈ t from (j.unique (project_stamped x)) ▸ hσ⟩
  rw [e]
  exact closed_stamp h.isCompact

variable (ι) in
lemma continuous_project : Continuous (project ι) :=
  continuous_iff_isClosed.mpr fun _ h => (project_zClosed ι h).isClosed

namespace Pass

variable (u : Pass ι G)

def gal : G →ₜ* AbsGal ℚ where
  toMonoidHom := (project ι).comp u.enter.toMonoidHom
  continuous_toFun := (continuous_project ι).comp u.enter.continuous

lemma surjective_gal [CompactSpace G] : Function.Surjective u.gal := by
  intro σ
  have : incline ι σ ∈ project ι ⁻¹' (range u.gal) :=
    zClosure_minimal (by rintro _ ⟨g,rfl⟩; exact ⟨g,rfl⟩)
      (project_zClosed ι (isCompact_range u.gal.continuous).isClosed)
      (u.dense.mem_zClosure _)
  rwa [mem_preimage,project_incline] at this

abbrev compact [CompactSpace G] [T2Space G] [IsTopologicalGroup G] : GalCompact G where
  projection := u.gal
  projection_surjective := u.surjective_gal

end Pass

/-! ## Restriction -/

variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

variable (ι) in
def level : Subgroup (bank ι) :=
  e.galMap.toMonoidHom.range.comap (project ι)

omit [NumberField F] in
lemma level_mem {x : bank ι} : x ∈ level ι e ↔ project ι x ∈ range e.galMap :=
  Iff.rfl

lemma level_dense {s : Set (level ι e)} {t : Set (bank ι)} (d : ZDense ℂ t)
    (h : ∀ x : level ι e, x.val ∈ t → x ∈ s) : ZDense ℂ s := by
  have c : ZClosed ℂ (level ι e : Set (bank ι))ᶜ :=
    project_zClosed ι (e.isOpen_range e.finite).isClosed_compl
  rw [zDense_subtype_iff]
  intro x hx
  have a : x ∈ zClosure ℂ (Subtype.val '' s) ∪ (level ι e : Set (bank ι))ᶜ := by
    refine zClosure_minimal ?_ (zClosed_zClosure.union c) (d.mem_zClosure x)
    intro y hy
    by_cases m : y ∈ level ι e
    · exact Or.inl (subset_zClosure ⟨⟨_,m⟩,h _ hy,rfl⟩)
    exact Or.inr m
  exact a.resolve_right (not_not.mpr hx)

variable (ι) in
def east : AbsGal F →* level ι e :=
  ((incline ι).comp e.galMap.toMonoidHom).codRestrict _ fun σ =>
    (level_mem e).mpr ⟨σ,(project_incline _).symm⟩

variable (ι) in
lemma east_dense : ZDense ℂ (range (east ι e)) := by
  refine level_dense e (incline_dense ι) ?_
  rintro ⟨x,hx⟩ ⟨τ,eq⟩
  change incline ι τ = x at eq; subst x
  rw [level_mem,project_incline] at hx
  obtain ⟨σ,rfl⟩ := hx
  exact ⟨σ,rfl⟩

variable [GalCompact G]

variable (ι G) in
structure Tour extends Pass ι G where
  project_enter (g : G) : project ι (enter g) = GalCompact.gal G g

namespace Tour
variable (u : Tour ι G)

def west : KF G e →* level ι e :=
  (u.enter.toMonoidHom.comp (KF.subtype G e).toMonoidHom).codRestrict _ fun k => by
    show u.enter k ∈ _
    rw [level_mem,u.project_enter]
    exact (mem_KF G e k).mp k.property

lemma continuous_west : Continuous (u.west e) :=
  (u.enter.continuous.comp continuous_subtype_val).subtype_mk _

lemma west_dense : ZDense ℂ (range (u.west e)) := by
  refine level_dense e u.dense ?_
  rintro ⟨x,hx⟩ ⟨g,eq⟩
  change u.enter g = x at eq
  subst x
  rw [level_mem,u.project_enter] at hx
  exact ⟨⟨g,(mem_KF G e g).mpr hx⟩,rfl⟩

end Tour
