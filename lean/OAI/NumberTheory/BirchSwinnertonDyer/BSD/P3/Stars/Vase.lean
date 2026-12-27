module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Density

/-!
# More on sections and representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {T U : C}

namespace Section

section
variable {X : Subtype p ⥤ C} {R : Subtype p → Prop}

lemma ext_iff_proj {x y : Section X R T} :
    x = y ↔ ∀ A a, x.proj A a = y.proj A a :=
  ⟨by rintro rfl; intros; rfl, fun h => by ext; exact h ..⟩

lemma represents_iff (x : Section X R T) :
    x.Represents ↔ ∀ U, Function.Bijective (fun f : U ⟶ T => x.pre f) := by
  constructor
  · intro h U
    exact ⟨fun _ _ e => h.hom_ext (ext_iff_proj.mp e),
      fun y => ⟨h.lift y,ext_iff_proj.mpr (h.lift_proj y)⟩⟩
  · intro h
    exact ⟨fun k => (h _).injective (ext_iff_proj.mpr k),
      fun y => ((h _).surjective y).imp (fun _ => ext_iff_proj.mp)⟩

@[simp]
lemma pre_id (x : Section X R T) : x.pre (𝟙 _) = x :=
  ext_iff_proj.mpr (fun _ _ => Category.id_comp _)

lemma pre_comp {V} (x : Section X R T) (f : V ⟶ U) (g : U ⟶ T) :
    x.pre (f ≫ g) = (x.pre g).pre f :=
  ext_iff_proj.mpr (fun _ _ => Category.assoc ..)

end


variable {X : Subtype q ⥤ C} {S : Subtype q → Prop} {R : Subtype p → Prop}

def narrow (x : Section X S T) (le : p ≤ q) (k : R ≤ S ∘ widen le) :
    Section ((restrict le).obj X) R T where
  proj A a := x.proj (widen le A) (k A a)
  w f _ _ := x.w ((widenFunctor le).map f) ..

lemma narrow_represents (x : Section X S T) (le : p ≤ q) (k : R ≤ S ∘ widen le)
    (h : ∀ T, Function.Bijective (fun y : Section X S T => y.narrow le k)) :
    (x.narrow le k).Represents ↔ x.Represents := by
  rw [represents_iff, represents_iff]
  refine forall_congr' fun U => ?_
  exact (h U).of_comp_iff' x.pre

end Section

namespace Span

variable {d : ℝ} (h : Span b p q d) {X : Subtype q ⥤ C}

lemma narrow (hx : Subdivision X) (S : Subtype q → Prop)
    (hs : ∀ ⦃A B⦄, S A → Trim A.val B.val → S B) (T) :
    Function.Bijective (fun y : Section X S T => y.narrow h.incl le_rfl) := by
  let R A := S A ∧ p A.val
  have k : Thick b S R :=
    ⟨fun _ t => t.1,@hs,
      fun _ s => ⟨d,h.pos,fun B t e => ⟨hs s t,h.cover B.property e⟩⟩⟩
  constructor
  · intro x y e
    apply (k.bijective h.large hx T).injective
    exact Section.ext_iff_proj.mpr (fun _ a =>
      Section.ext_iff_proj.mp e ⟨_,a.2⟩ a.1)
  · intro y
    let z : Section X R T :=
      ⟨fun _ a => y.proj ⟨_,a.2⟩ a.1,
        fun f a c => y.w (A:=⟨_,a.2⟩) (B:=⟨_,c.2⟩) (homOfLE (leOfHom f)) a.1 c.1⟩
    obtain ⟨x,e⟩ := (k.bijective h.large hx T).surjective z
    exact ⟨x,Section.ext_iff_proj.mpr (fun A a =>
      Section.ext_iff_proj.mp e (widen h.incl A) ⟨a,A.property⟩)⟩

end Span

/-- A representation at a star predicate. -/
structure Vase (X : Subtype p ⥤ C) (R : Subtype p → Prop) where
  obj : C
  leg : Section X R obj
  rep : leg.Represents

namespace Vase

variable {X : Subtype p ⥤ C} {R S Q : Subtype p → Prop}
variable (V : Vase X R) (W : Vase X S)

def chosen (X : Subtype p ⥤ C) (R) [HasLimit (sectionDiagram X R)] : Vase X R where
  obj := limit _
  leg := .ofCone (limit.cone (sectionDiagram X R))
  rep := .ofIsLimit (limit.isLimit _)

lemma injective (T) : Function.Injective (V.leg.pre (U:=T)) :=
  ((Section.represents_iff _).mp V.rep T).injective

lemma surjective (T) : Function.Surjective (V.leg.pre (U:=T)) :=
  ((Section.represents_iff _).mp V.rep T).surjective

def res (k : S ≤ R) : V.obj ⟶ W.obj :=
  W.rep.lift (V.leg.shrink k)

lemma res_leg (k : S ≤ R) : W.leg.pre (V.res W k) = V.leg.shrink k :=
  Section.ext_iff_proj.mpr (W.rep.lift_proj _)

lemma pre_res (f : T ⟶ V.obj) (k : S ≤ R) :
    W.leg.pre (f ≫ V.res W k) = (V.leg.pre f).shrink k := by
  rw [Section.pre_comp, res_leg]; rfl

lemma res_id : V.res V le_rfl = 𝟙 _ :=
  V.injective _ ((V.res_leg V le_rfl).trans (V.leg.pre_id).symm)

lemma res_comp (Y : Vase X Q) (k : S ≤ R) (j : Q ≤ S) :
    V.res W k ≫ W.res Y j = V.res Y (j.trans k) := by
  apply Y.injective
  rw [V.res_leg Y, W.pre_res, V.res_leg]; rfl

def iso (V' : Vase X R) : V.obj ≅ V'.obj where
  hom := V.res V' le_rfl
  inv := V'.res V le_rfl
  hom_inv_id := by rw [res_comp, res_id]
  inv_hom_id := by rw [res_comp, res_id]

/-! ### Pullback of vases -/

/-- Sections over P are sections over R matched to sections over S
on their overlap Q. -/
structure Match (X : Subtype p ⥤ C) {P : Subtype p → Prop}
    (l : R ≤ P) (r : S ≤ P) (i : Q ≤ R) (j : Q ≤ S) : Prop where
  ext {T : C} {x y : Section X P T} :
    x.shrink l = y.shrink l → x.shrink r = y.shrink r → x = y
  glue {T : C} (x : Section X R T) (y : Section X S T) :
    x.shrink i = y.shrink j → ∃ z : Section X P T, z.shrink l = x ∧ z.shrink r = y

variable {P : Subtype p → Prop} {l : R ≤ P} {r : S ≤ P} {i : Q ≤ R} {j : Q ≤ S}

lemma pb (Y : Vase X Q) (Z : Vase X P) (h : Match X l r i j) :
    IsPullback (Z.res V l) (Z.res W r) (V.res Y i) (W.res Y j) := by
  refine .mk' (by rw [res_comp, res_comp]) ?_ ?_
  · intro T x y f g
    apply Z.injective
    exact h.ext (by rw [← Z.pre_res V, ← Z.pre_res V, f])
      (by rw [← Z.pre_res W, ← Z.pre_res W, g])
  · intro T x y e
    obtain ⟨z,f,g⟩ := h.glue (V.leg.pre x) (W.leg.pre y) (by
      rw [← V.pre_res Y, ← W.pre_res Y, e])
    obtain ⟨k,rfl⟩ := Z.surjective T z
    exact ⟨k,V.injective _ ((Z.pre_res ..).trans f),W.injective _ ((Z.pre_res ..).trans g)⟩

include V W in
lemma exists_parent [HasPullbacks C] (Y : Vase X Q) (h : Match X l r i j) :
    Nonempty (Vase X P) := by
  let a := V.res Y i
  let b := W.res Y j
  obtain ⟨z,f,g⟩ := h.glue (V.leg.pre (pullback.fst a b)) (W.leg.pre (pullback.snd a b))
    (by rw [← V.pre_res Y, ← W.pre_res Y]; exact congrArg _ pullback.condition)
  refine ⟨_,z,(Section.represents_iff _).mpr ?_⟩
  intro T
  have fst (x : T ⟶ pullback a b) :
      V.leg.pre (x ≫ pullback.fst a b) = (z.pre x).shrink l := by
    rw [Section.pre_comp, ← f]; rfl
  have snd (x : T ⟶ pullback a b) :
      W.leg.pre (x ≫ pullback.snd a b) = (z.pre x).shrink r := by
    rw [Section.pre_comp, ← g]; rfl
  constructor
  · intro x y e
    beta_reduce at e
    exact pullback.hom_ext (V.injective _ (by rw [fst,fst,e])) (W.injective _ (by rw [snd,snd,e]))
  · intro s
    obtain ⟨x,hx⟩ := V.surjective T (s.shrink l)
    obtain ⟨y,hy⟩ := W.surjective T (s.shrink r)
    have e : x ≫ a = y ≫ b := by
      apply Y.injective
      rw [V.pre_res Y, W.pre_res Y, hx, hy]; rfl
    exact ⟨pullback.lift x y e,h.ext (by rw [← fst,pullback.lift_fst,hx])
      (by rw [← snd,pullback.lift_snd,hy])⟩

lemma match_of_thick (hp : Habitat b p) (hx : Subdivision X)
    (k : Thick b P (fun A => R A ∨ S A))
    (q : ∀ A, R A → S A → Q A)
    (hr : ∀ ⦃A B⦄, R A → A ≤ B → R B)
    (hs : ∀ ⦃A B⦄, S A → A ≤ B → S B) :
    Match X l r i j := by
  constructor
  · intro T x y f g
    exact (k.bijective hp hx T).injective (Section.ext_iff_proj.mpr
      (by rintro A (a|a); exact Section.ext_iff_proj.mp f A a; exact Section.ext_iff_proj.mp g A a))
  · intro T x y e
    have t : ∀ A, R A ∨ S A → ∃ f : T ⟶ X.obj A,
        (∀ a, f = x.proj A a) ∧ (∀ a, f = y.proj A a) := by
      rintro A (a|a)
      · exact ⟨x.proj A a,fun _ => rfl, fun b => Section.ext_iff_proj.mp e A (q A a b)⟩
      · exact ⟨y.proj A a,fun b => Section.ext_iff_proj.mp e.symm A (q A b a),fun _ => rfl⟩
    choose f u v using t
    obtain ⟨z,hz⟩ := (k.bijective hp hx T).surjective ⟨f, by
      rintro A B g (a|a) _
      · rw [u A _ a, u B _ (hr a g.le)]
        exact x.w g ..
      · rw [v A _ a, v B _ (hs a g.le)]
        exact y.w g ..⟩
    exact ⟨z,
      Section.ext_iff_proj.mpr fun A a => (Section.ext_iff_proj.mp hz A (.inl a)).trans (u ..),
      Section.ext_iff_proj.mpr fun A a => (Section.ext_iff_proj.mp hz A (.inr a)).trans (v ..)⟩

end Vase

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
