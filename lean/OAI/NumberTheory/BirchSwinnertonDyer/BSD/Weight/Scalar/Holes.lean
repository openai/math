module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Punctures on the model

We promote bijections on missing points over K and k to an actual
open complement of a regular cut. This also gives the patches used
for gluing one hole at a time.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch BSD.Plate

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {k : Type} [Field k] {f : Fr}

section

variable {X Y : QP R}

lemma zero_cut {i : X ⟶ Y} (h : QP.ClosedCodim i 1) :
    ∃ c : Cut Y.space, c.Regular ∧ Cut.CutBy c.single i.hom := by
  exact h.exists_cut

abbrev mark (X : QP R) (x : X.space.pt (.id R)) : QP.trivial R ⟶ X :=
  QP.const _ x

lemma mark_codim (dim : X.Dim 1) (x : X.space.pt (.id R)) :
    QP.ClosedCodim (mark X x) 1 :=
  .of_dim (QP.trivial_dim _) dim rfl

lemma mark_range (x : X.space.pt (.id R)) {a : R →+* S} (y : X.space.pt a) :
    y ∈ Set.range ((mark X x).hom.app a) ↔ y = X.space.map a rfl x :=
  ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩

lemma mark_bc (x : X.space.pt (.id R)) (a : R →+* S) :
    (mark X x).bc a = mark (X.bc a) (X.space.map a rfl x) :=
  QP.hom_ext (Sch.hom_ext fun b _ => (X.space.map_map a rfl b rfl x).symm)

lemma mark_zero (x : X.space.pt (.id R)) {a : R →+* S} {c : Cut X.space}
    (h : Cut.CutBy c.single (mark X x).hom) (y : X.space.pt a) :
    c.Zero y ↔ y = X.space.map a rfl x := by
  rw [← mark_range, h.range]
  exact ⟨fun t _ => t,fun t => t ()⟩

lemma regular_one : (1 : Cut X.space).Regular :=
  ⟨fun x h => ((Cut.one_good x).not_zero h).elim⟩

variable {E : Set (X.space.pt (.id R))}

structure Separate (E : Set (X.space.pt (.id R))) : Prop where
  inj {k : Type} [Field k] (a : R →+* k) : E.InjOn (X.space.map a rfl)

lemma Separate.subset (h : Separate E) {S} (g : S ⊆ E) : Separate S :=
  ⟨fun a => (h.inj a).mono g⟩

lemma Separate.cut (dim : X.Dim 1) (fin : E.Finite) (h : Separate E) :
    ∃ c : Cut X.space, c.Regular ∧
      ∀ {k : Type} [Field k] {a : R →+* k} (y : X.space.pt a),
        c.Zero y ↔ y ∈ X.space.map a rfl '' E := by
  induction E,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,regular_one,fun y => iff_of_false (Cut.one_good y).not_zero (by simp)⟩
  | @insert x E hx _ ih =>
    obtain ⟨d,r,g⟩ := ih (h.subset (Set.subset_insert ..))
    obtain ⟨c,s,t⟩ := zero_cut (mark_codim dim x)
    refine ⟨c*d,s.mul r ?_,fun y => ?_⟩
    · intro k _ a y z w
      obtain ⟨u,hu,rfl⟩ := (g _).mp w
      exact hx ((h.inj a (.inr hu) (.inl rfl) ((mark_zero x t _).mp z)) ▸ hu)
    · rw [Cut.mul_zero,mark_zero x t,g,Set.image_insert_eq,Set.mem_insert_iff]

end

open IsLocalRing in
lemma two_fibers (a : f.R →+* k) :
    (∃ b : K →+* k, b.comp f.gen = a) ∨ (∃ b : f.k →+* k, b.comp f.red = a) := by
  by_cases inj : Function.Injective a
  · exact .inl ⟨IsFractionRing.lift inj,RingHom.ext (IsFractionRing.lift_algebraMap inj)⟩
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨x,y,g,h⟩ := inj
  have : IsLocalHom a := by
    constructor
    intro z hz
    obtain ⟨D,r,_⟩ := f.DVR {x,y,z} (by simp)
    let t := a.comp D.subtype
    have : RingHom.ker t ≠ ⊥ := fun e =>
      h (congrArg Subtype.val (((RingHom.injective_iff_ker_eq_bot _).mpr e)
        (a₁ := ⟨x,r (by simp)⟩) (a₂ := ⟨y,r (by simp)⟩) g))
    have u := eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal this)
    have : IsUnit (⟨z,r (by simp)⟩ : D) := notMem_maximalIdeal.mp (by
      rw [← u,RingHom.mem_ker]
      exact hz.ne_zero)
    exact this.map D.subtype
  exact .inr ⟨ResidueField.lift a,by ext; simp [Fr.red]⟩

lemma open_le_ac {X : QP k} [IsAlgClosed k] {V W : X.space.OpenSub}
    (h : ∀ x : X.space.pt (.id k), V.contains x → W.contains x) : V ≤ W := by
  have := LocallyOfFiniteType.jacobsonSpace X.space.scheme.hom
  apply OpenSub.le_of_field
  intro L _ a x
  rw [V.contains_local,W.contains_local]
  by_contra! hx
  obtain ⟨y,⟨hy,n⟩,c⟩ := nonempty_inter_closedPoints
    (Z := (V.opens : Set X.space.scheme.left) ∩ (W.opens : Set X.space.scheme.left)ᶜ) ⟨X.space.support x,hx⟩
    (V.opens.isOpen.isLocallyClosed.inter W.opens.isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨z,rfl⟩ := (range_support (X := X.space)).ge c
  exact n ((W.contains_local _).mp (h z ((V.contains_local _).mpr hy)))

variable {X U : QP f.R}

lemma open_le {V W : X.space.OpenSub}
    (a : ∀ x : X.space.pt f.gen, V.contains x → W.contains x)
    (b : ∀ x : X.space.pt f.red, V.contains x → W.contains x) : V ≤ W := by
  have h : V.bc f.gen ≤ W.bc f.gen := open_le_ac (X := X.bc f.gen) a
  have g : V.bc f.red ≤ W.bc f.red := open_le_ac (X := X.bc f.red) b
  apply OpenSub.le_of_field
  intro L _ e x
  rcases two_fibers e with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact OpenSub.contains_mono h (x := show (X.bc f.gen).space.pt t from x)
  · exact OpenSub.contains_mono g (x := show (X.bc f.red).space.pt t from x)

lemma open_eq {V W : X.space.OpenSub}
    (a : ∀ x : X.space.pt f.gen, V.contains x ↔ W.contains x)
    (b : ∀ x : X.space.pt f.red, V.contains x ↔ W.contains x) : V = W :=
  le_antisymm (open_le (fun x => (a x).mp) fun x => (b x).mp)
    (open_le (fun x => (a x).mpr) fun x => (b x).mpr)

variable {j : U ⟶ X} {E : Set (X.space.pt (.id f.R))}

lemma separate
    (a : E.InjOn (X.space.map f.gen rfl))
    (b : E.InjOn (X.space.map f.red rfl)) :
    Separate E := by
  constructor
  intro L _ e x hx y hy w
  rcases two_fibers e with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact a hx hy (X.space.map_injective_ff (ff_field t) rfl
      (by rw [map_map,map_map]; exact w))
  · exact b hx hy (X.space.map_injective_ff (ff_field t) rfl
      (by rw [map_map,map_map]; exact w))

/-- A specified section set enumerating the boundary of j. -/
structure Holes (j : U ⟶ X) (E : Set (X.space.pt (.id f.R))) : Prop where
  fin : E.Finite
  sep : Separate E
  field {k : Type} [Field k] {a : f.R →+* k} (x : X.space.pt a) :
    x ∈ Set.range (j.hom.app a) ↔ x ∉ X.space.map a rfl '' E

lemma Holes.bij (h : Holes j E) (a : f.R →+* k) :
    Set.BijOn (X.space.map a rfl) E (Set.range (j.hom.app a))ᶜ := by
  have : (Set.range (j.hom.app a))ᶜ = X.space.map a rfl '' E :=
    Set.ext fun x => by rw [Set.mem_compl_iff,h.field,not_not]
  rw [this]
  exact (h.sep.inj a).bijOn_image

lemma Holes.punctures (h : Holes j E) :
    Punctures f.gen f.red j.hom :=
  ⟨E,h.fin,h.bij _,h.bij _⟩

lemma holes_mk [IsOpenImmersion j.hom.scheme.left] (dim : X.Dim 1) (fin : E.Finite)
    (a : Set.BijOn (X.space.map f.gen rfl) E (Set.range (j.hom.app f.gen))ᶜ)
    (b : Set.BijOn (X.space.map f.red rfl) E (Set.range (j.hom.app f.red))ᶜ) :
    Holes j E := by
  have s := separate a.injOn b.injOn
  obtain ⟨c,_,g⟩ := s.cut dim fin
  have h {k : Type} [Field k] {i : f.R →+* k} (x : X.space.pt i) :
      c.basic.contains x ↔ x ∉ X.space.map i rfl '' E :=
    (c.field x).trans (not_congr (g x))
  have e : j.openRange = c.basic :=
    open_eq (fun x => by rw [h,a.image_eq,Set.mem_compl_iff,not_not]; rfl)
      (fun x => by rw [h,b.image_eq,Set.mem_compl_iff,not_not]; rfl)
  rw [← e] at h
  exact ⟨fin,s,h⟩

lemma holes [IsOpenImmersion j.hom.scheme.left] (dim : X.Dim 1)
    (p : Punctures f.gen f.red j.hom) :
    ∃ E, Holes j E := by
  obtain ⟨E,fin,a,b⟩ := p
  exact ⟨E,holes_mk dim fin a b⟩

namespace Holes

lemma cut [IsOpenImmersion j.hom.scheme.left] (h : Holes j E) (dim : X.Dim 1) :
    ∃ c : Cut X.space, c.Regular ∧ QP.Realizes c.basic j := by
  obtain ⟨c,r,g⟩ := h.sep.cut dim h.fin
  exact ⟨c,r,QP.realizes_of_field _ _ (fun x =>
    (h.field x).trans ((not_congr (g x).symm).trans (c.field x).symm))⟩

lemma remove (dim : X.Dim 1) (fin : E.Finite) (sep : Separate E) :
    ∃ (V : QP f.R) (s : V ⟶ X), Holes s E ∧ IsOpenImmersion s.hom.scheme.left := by
  obtain ⟨c,_,g⟩ := sep.cut dim fin
  refine ⟨_,X.basicι c, ⟨fin,sep,fun x => ?_⟩, inferInstance⟩
  rw [← g x, ← c.field x]
  exact (QP.realizes_incl c.basic _).range _

variable [IsOpenImmersion j.hom.scheme.left]

lemma conn (h : Holes j E) (dim : X.Dim 1)
    (g : ConnectedSpace (U.bc f.gen).space.scheme.left) :
    ConnectedSpace (X.bc f.gen).space.scheme.left := by
  obtain ⟨c,r,t⟩ := h.cut dim
  let w := (j.bc f.gen).hom.scheme.left
  have : Smooth (X.space.bc f.gen).scheme.hom := (X.bc f.gen).smooth
  have : IsSchemeTheoreticallyDominant w :=
    ((t.bc f.gen).prop _).mpr (r.bc f.gen).dense
  have : QuasiCompact w := (j.bc f.gen).qc
  rw [connectedSpace_iff_univ, ← w.denseRange.closure_range]
  exact (isConnected_range w.continuous).closure

lemma boundary (h : Holes j E) (dim : X.Dim 1) :
    ∃ (Z : QP f.R) (i : Z ⟶ X), QP.ClosedCodim i 1 ∧ QP.Complement i j := by
  obtain ⟨c,r,t⟩ := h.cut dim
  refine ⟨_,X.zeroι c r,X.zero_codim _ _, (X.zero_codim _ _).closed,inferInstance,fun x => ?_⟩
  exact (t.range x).trans ((c.field x).trans (not_congr (c.range_ι x).symm))

variable {x : X.space.pt (.id f.R)}

lemma complement (h : Holes j {x}) : QP.Complement (mark X x) j := by
  refine ⟨inferInstance,inferInstance,fun y => ?_⟩
  rw [mark_range,h.field,Set.image_singleton]
  rfl

omit [IsOpenImmersion j.hom.scheme.left] in
lemma missesOne (h : Holes j {x}) : MissesOne f.gen f.red j.hom x := by
  constructor
  · rw [← (h.bij _).image_eq,Set.image_singleton]
  · rw [← (h.bij _).image_eq,Set.image_singleton]

lemma iso (h : Holes j ∅) : IsIso j.hom := by
  rw [isIso_iff_app]
  intro R _ a
  refine ⟨j.hom.app_injective_of_mono _, fun x => ?_⟩
  have : ⊤ ≤ j.openRange := OpenSub.le_of_field (fun {_ _ _ y} _ =>
    (h.field y).mpr (by simp))
  exact OpenSub.contains_mono this (x := x) (by simp)

variable {V : QP f.R} {s : V ⟶ X} [IsOpenImmersion s.hom.scheme.left]

private lemma insertLift (h : Holes j E) (i : E) (g : Holes s (E \ {i.val})) :
    ∃ (e : U ⟶ V), e.hom ≫ s.hom = j.hom ∧ IsOpenImmersion e.hom.scheme.left := by
  have le : j.openRange ≤ s.openRange := OpenSub.le_of_field (fun {_ _ _ y} hy =>
    (g.field _).mpr (fun z => (h.field _).mp hy (Set.image_mono Set.sdiff_subset z)))
  have q := congrArg QP.Hom.hom (s.realizes.lift_comp j (fun y =>
    OpenSub.contains_mono le (j.realizes.contains y)))
  refine ⟨_,q,?_⟩
  rw [QP.comp_hom] at q
  refine @IsOpenImmersion.of_comp _ _ _ _ s.hom.scheme.left _ ?_
  rw [← Over.comp_left, ← scheme_comp,q]
  infer_instance

omit [IsOpenImmersion j.hom.scheme.left] [IsOpenImmersion s.hom.scheme.left] in
private lemma inserted (h : Holes j E) (i : E) (g : Holes s (E \ {i.val})) (a : f.R →+* k) :
    X.space.map a rfl i.val ∈ Set.range (s.hom.app a) :=
  (g.field _).mpr (fun ⟨_,⟨hx,n⟩,e⟩ => n (h.sep.inj a hx i.property e))

omit [IsOpenImmersion j.hom.scheme.left] [IsOpenImmersion s.hom.scheme.left] in
private lemma gap (h : Holes j E) (i : E) (g : Holes s (E \ {i.val}))
    {a : f.R →+* k} {y : X.space.pt a} (hy : y ∈ Set.range (s.hom.app a)) :
    y ∉ Set.range (j.hom.app a) ↔ X.space.map a rfl i.val = y := by
  rw [h.field,not_not]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have : z = i.val := by
      by_contra n; exact (g.field _).mp hy ⟨_, ⟨hz,n⟩, rfl⟩
    rw [this]
  · exact fun q => ⟨_,i.property,q⟩

omit [IsOpenImmersion j.hom.scheme.left] in
private lemma onPatch {e : U ⟶ V} (w : e.hom ≫ s.hom = j.hom)
    {a : f.R →+* k} (y : V.space.pt a) :
    y ∈ Set.range (e.hom.app a) ↔ s.hom.app _ y ∈ Set.range (j.hom.app a) := by
  rw [← w]
  exact exists_congr fun _ => (s.hom.app_injective_of_mono _).eq_iff.symm

omit [IsOpenImmersion j.hom.scheme.left] in
private lemma onePatch (h : Holes j E) (i : E) (g : Holes s (E \ {i.val}))
    {e : U ⟶ V} (w : e.hom ≫ s.hom = j.hom) :
    ∃ x, Holes e {x} := by
  obtain ⟨x,hx⟩ := show i.val ∈ Set.range (s.hom.app _) from
    (s.openRange.contains_map_local_iff i.val f.red rfl).mp (h.inserted i g f.red)
  refine ⟨x,Set.finite_singleton x,⟨fun _ => fun _ a _ b _ => Set.subsingleton_singleton a b⟩,?_⟩
  intro L _ a y
  rw [onPatch w,Set.image_singleton,Set.mem_singleton_iff]
  symm; apply not_iff_comm.mp
  rw [h.gap i g ⟨_,rfl⟩,← hx,← s.hom.naturality]
  exact (s.hom.app_injective_of_mono a).eq_iff.trans eq_comm

end Holes

lemma etale_dim {X Y : Sch R} (u : X ⟶ Y) [Etale u.scheme.left] {n : ℕ}
    (h : SmoothOfRelativeDimension n Y.scheme.hom) : SmoothOfRelativeDimension n X.scheme.hom := by
  rw [← Over.w u.scheme]
  simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 n u.scheme.left Y.scheme.hom

variable [IsOpenImmersion j.hom.scheme.left]

theorem patches (dim : X.Dim 1) (pun : Punctures f.gen f.red j.hom)
    {V : Sch f.R} (p : V ⟶ U.space) [Etale p.scheme.left] [IsFinite p.scheme.left]
    (one : ∀ {W : QP f.R} (e : U ⟶ W) [IsOpenImmersion e.hom.scheme.left] {x},
      W.Dim 1 → Holes e {x} → Compactifies f.gen f.red e.hom p) :
    Compactifies f.gen f.red j.hom p := by
  obtain ⟨E,h⟩ := holes dim pun
  rcases E.eq_empty_or_nonempty with rfl|ne
  · have := h.iso
    have := (isIso_scheme_iff j.hom).mpr h.iso
    refine ⟨V,𝟙 V,p ≫ j.hom, .of (.of_horiz_isIso ⟨by rw [Category.id_comp]⟩),.iso ..,
      etale_dim p (etale_dim j.hom dim),?_⟩
    rw [scheme_comp,Over.comp_left]
    infer_instance
  have := h.fin.to_subtype
  have := ne.to_subtype
  choose W s g op using fun i : E => Holes.remove dim (h.fin.sdiff (t := {i.val}))
    (h.sep.subset Set.sdiff_subset)
  choose e w opens using fun i => h.insertLift i (g i)
  suffices Panels (fun i => (e i).hom) j.hom (fun i => (s i).hom) by
    apply this.compactifies
    intro i
    obtain ⟨x,q⟩ := h.onePatch i (g i) (w i)
    exact one _ (etale_dim (s i).hom dim) q
  refine ⟨opens,.of_field op ?_,w,?_⟩
  · intro L _ a x
    by_cases hx : x ∈ Set.range (j.hom.app a)
    · let i : E := Classical.ofNonempty
      rw [← w i] at hx
      obtain ⟨y,rfl⟩ := hx
      exact ⟨i,_,rfl⟩
    · rw [h.field,not_not] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      let i : E := ⟨y,hy⟩
      exact ⟨i,h.inserted i (g i) a⟩
  · intro i l ne
    apply Panels.pb_open _ _ _ _ ((w i).trans (w l).symm)
    intro L _ a x hx
    rw [Holes.onPatch (w i)]
    by_contra n
    exact ne (Subtype.ext (h.sep.inj a i.property l.property
      (((h.gap i (g i) ⟨_,rfl⟩).mp n).trans ((h.gap l (g l) hx).mp n).symm)))

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
