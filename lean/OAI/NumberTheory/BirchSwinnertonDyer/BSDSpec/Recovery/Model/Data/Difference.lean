module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-! # Subtraction is a morphism -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open CategoryTheory BSD.Common

open AlgebraicGeometry LineBundle

variable {R : Type} [CommRing R] {X Y Z : Sch R}

lemma prod_property (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (hx : P X.scheme.hom) (hy : P Y.scheme.hom) :
    P (X.prod Y).scheme.hom := by
  rw [← Over.w (X.prodFst Y).scheme]
  exact P.comp_mem _ _ (Sch.prodFst_prop P hy) hx

lemma prod_proper [IsProper X.scheme.hom] [IsProper Y.scheme.hom] :
    IsProper (X.prod Y).scheme.hom := prod_property _ inferInstance inferInstance

attribute [local instance] prod_proper

local instance prod_smooth [Smooth X.scheme.hom] [Smooth Y.scheme.hom] :
    Smooth (X.prod Y).scheme.hom := prod_property _ inferInstance inferInstance

lemma lift_fields [AlgebraicGeometry.IsReduced X.scheme.left]
    (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left] (u : X ⟶ Z)
    (h : ∀ {F : Type} [Field F] (f : R →+* F) (x : X.pt f), ∃ y, i.app f y = u.app f x) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  apply Sch.lift_closed
  rintro _ ⟨p,rfl⟩
  obtain ⟨F,_,f,x,rfl⟩ := Sch.exists_support_field p
  rw [← Sch.support_app]
  exact (Sch.range_app_field i _).mp (h f x)

lemma ext_fields [AlgebraicGeometry.IsReduced X.scheme.left] [IsSeparated Y.scheme.hom]
    (u v : X ⟶ Y)
    (h : ∀ {F : Type} [Field F] (f : R →+* F) (x : X.pt f), u.app f x = v.app f x) :
    u = v := by
  have := Y.separated_iff.mp inferInstance
  obtain ⟨w,e⟩ := lift_fields Y.diagonal (Sch.prodLift u v)
    (fun f x => ⟨u.app _ x,Prod.ext rfl (h f x)⟩)
  exact Sch.hom_ext fun _ x =>
    have eq := congr($(e).app _ x)
    (congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)

/-! ### Working with frames in product bundles -/

section
variable {L : LineBundle X} {N : LineBundle Y} {ι κ : Type}

abbrev box (L : LineBundle X) (N : LineBundle Y) :=
  L.pull (X.prodFst Y) * N.pull (X.prodSnd Y)

def exterior (s : ι → L.Section) (t : κ → N.Section) :
    ι × κ → (box L N).Section :=
  fun p => ((s p.1).pull (X.prodFst Y)).mul ((t p.2).pull (X.prodSnd Y))

variable {S : Type} [CommRing S] {f : R →+* S}

def cross (x : L.Total f) (y : N.Total f) : (box L N).Total f :=
  ⟨⟨x.point,y.point⟩,x.frame.mul y.frame⟩

lemma cross_coord (s : ι → L.Section) (t : κ → N.Section) (x : L.Total f) (y : N.Total f)
    (p) : (cross x y).coord (exterior s t p) = x.coord (s p.1) * y.coord (t p.2) :=
  LineMod.Frame.coord_mul ..

lemma ps_separates : Separates (PS.coord R : ι → _) := by
  apply (Generated.separates_iff_mono (PS.generated R ι)).mpr
  rw [Generated.toPS_coord]
  infer_instance

end

namespace Shape
variable {M : Data} (b : M.Shape X)

abbrev bundle := (PS.hyperplane R M.Ix).pull b.emb
def sections : M.Ix → b.bundle.Section := fun i => (PS.coord R i).pull b.emb

lemma separates : Separates b.sections :=
  ps_separates.pull _ ((Sch.mono_scheme_iff _).mp inferInstance)

variable {S : Type} [CommRing S] {f : R →+* S} {x : X.pt f} {v : M.Tuple S}

def frame (hx : b.coords x v) : b.bundle.Total f :=
  ⟨x, PS.Point.Coords.frame hx⟩

lemma frame_coord (hx : b.coords x v) (i) :
    (b.frame hx).coord (b.sections i) = v i :=
  PS.Point.Coords.frame_coord hx i

/-! ### A Segre embedding -/

variable {ι : Type}

lemma segre_sep : Separates (exterior b.sections (PS.coord R : ι → _)) :=
  b.separates.prod ps_separates

def segre : X.prod (PS R ι) ⟶ PS R (M.Ix × ι) :=
  Generated.toPS b.segre_sep.generated

instance [Finite ι] : IsClosedImmersion (b.segre (ι := ι)).scheme.left := by
  have := b.proper
  exact b.segre_sep.closed

lemma segre_coords (hx : b.coords x v) {y : (PS R ι).pt f} {w}
    (hy : PS.Point.Coords y w) :
    PS.Point.Coords (b.segre.app f (x,y)) (fun p => v p.1 * w p.2) := by
  let u : (PS.hyperplane R ι).Total f := ⟨y,hy.frame⟩
  have e (j) : u.coord (PS.coord R j) = w j := hy.frame_coord j
  have hc := Generated.coords_toPS b.segre_sep.generated (cross (b.frame hx) u)
  simp only [cross_coord,frame_coord,e] at hc
  exact hc

end Shape

variable {M : Data} {T : Table} {z : R}
variable {S F : Type} [CommRing S] [Field F]

lemma map_start (f : R →+* S) :
    f ∘ M.start T z = M.start T (f z) :=
  funext fun _ => map_ink ..

namespace Shape

lemma coords.ok {b : M.Shape X} {f : R →+* F} {x : X.pt f} {v} (h : b.coords x v) :
    M.OK v := ⟨h.ne,h.lies⟩

lemma exists_coords (b : M.Shape X) (f : R →+* F) (v) :
    (∃ x : X.pt f, b.coords x v) ↔ M.OK v := by
  rw [b.range_coords,span_coords_iff]
  rfl

/-- Table for a group scheme. The identity coordinates generate
even without going to fields; subtraction charts cover, and
agree with the operation on all field points. -/
structure Matches {G : GS R} (b : M.Shape G.space) (T : Table) (z : R) : Prop where
  zero : b.coords (0 : G.pt (.id R)) (M.start T z)
  cover {F : Type} [Field F] (f : R →+* F) {v w : M.Tuple F} :
    M.OK v → M.OK w → ∃ c ∈ T.2, M.formula (f z) c v w ≠ 0
  subtract {F : Type} [Field F] {f : R →+* F} {x y : G.pt f} {v w u : M.Tuple F} :
    b.coords x v → b.coords y w → M.Gives T (f z) v w u → b.coords (x-y) u

namespace Matches

variable {G : GS R} {b : M.Shape G.space} (h : b.Matches T z)
include h

lemma identity (f : R →+* S) :
    b.coords (0 : G.pt f) (M.start T (f z)) := by
  have h₁ := h.zero.map f (by rfl : f.comp (.id R) = f)
  rw [map_start] at h₁
  change b.coords (G.map f rfl 0) _ at h₁
  rwa [map_zero] at h₁

end Matches
end Shape

/-- Field test over a given ring. -/
structure Works (M : Data) (T : Table) (z : R) : Prop where
  coh {F : Type} [Field F] (f : R →+* F) (v w a b) : M.Coherent T (f z) v w a b
  laws {F : Type} [Field F] (f : R →+* F) (x y t a b u v) : M.Laws T (f z) x y t a b u v

lemma groupTest_iff {N : ℕ} :
    M.GroupTest N T ↔ M.Printed N T ∧ M.Works T (slot N) := by
  rw [GroupTest,and_congr_right_iff]
  intro _
  constructor
  · intro h
    exact ⟨fun f => (h _ _ (slot_sent f)).1,fun f => (h _ _ (slot_sent f)).2⟩
  · intro h F _ z hz
    obtain ⟨f,rfl⟩ := exists_base_hom hz
    exact ⟨h.coh f,h.laws f⟩

lemma Shape.Matches.works {G : GS R} {b : M.Shape G.space} (h : b.Matches T z) :
    M.Works T z := by
  constructor
  · intro F _ f v w a b'
    refine ⟨(h.identity f).ok,h.cover f,fun ha hb => ?_⟩
    obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr ha.1
    obtain ⟨y,hy⟩ := (b.exists_coords f _).mpr ha.2.1
    exact ⟨(h.subtract hx hy ha).ok,((h.subtract hx hy ha).align (h.subtract hx hy hb)).mpr rfl⟩
  · intro F _ f v w t a c l r
    let : AddCommGroup (G.space.pt f) := G.group f
    have h0 := h.identity f
    refine ⟨fun h₁ => ?_,fun h₁ => ?_,fun h₁ h₂ => ?_,fun h₁ h₂ h₃ h₄ => ?_⟩
    · obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr h₁.1
      exact ((h.subtract hx h0 h₁).align hx).mpr (sub_zero _)
    · obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr h₁.1
      exact ((h.subtract hx hx h₁).align h0).mpr (sub_self _)
    · obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr h₁.2.1
      exact ((h.subtract h0 (h.subtract h0 hx h₁) h₂).align hx).mpr (by simp)
    · obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr h₁.1
      obtain ⟨y,hy⟩ := (b.exists_coords f _).mpr h₁.2.1
      obtain ⟨u,hu⟩ := (b.exists_coords f _).mpr h₂.2.1
      exact ((h.subtract (h.subtract hx hy h₁) hu h₂).align
        (h.subtract (h.subtract hx hu h₃) hy h₄)).mpr (sub_right_comm ..)

namespace Works
variable (h : M.Works T z)
include h

lemma cover (f : R →+* F) {v w} (hv : M.OK v) (hw : M.OK w) :
    ∃ c ∈ T.2, M.formula (f z) c v w ≠ 0 :=
  (h.coh f v w 0 0).2.1 hv hw

lemma gives (f : R →+* F) {v w} (hv : M.OK v) (hw : M.OK w) :
    ∃ u, M.Gives T (f z) v w u := by
  obtain ⟨c,hc,hn⟩ := h.cover f hv hw
  exact ⟨_,hv,hw,hn,c,hc,rfl⟩

lemma spans : Ideal.span (Set.range (M.start T z)) = ⊤ := by
  by_contra ne
  obtain ⟨I,_,hi⟩ := Ideal.exists_le_maximal _ ne
  let := Ideal.Quotient.field I
  exact (h.coh (Ideal.Quotient.mk I) 0 0 0 0).1.1 (by
    rw [← map_start]
    exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
      (hi (Ideal.subset_span (Set.mem_range_self i))))

lemma lies [IsDomain R] : M.Lies (M.start T z) := by
  intro e he
  apply IsFractionRing.injective R (FractionRing R)
  rw [M.map_eval,map_start,map_zero]
  exact (h.coh _ 0 0 0 0).1.2 e he

end Works

/-! ### The matrix of charts -/

section poly
open MvPolynomial

def polyChart (M : Data) (z : R) (c : LC) (i : M.Ix) : MvPolynomial (M.Ix × M.Ix) R :=
  spell (ink z) (Prod.map M.idx M.idx) (ofDegree M.d (c.getD i.val []))

lemma polyChart_hom (M : Data) (z : R) (c i) : (M.polyChart z c i).IsHomogeneous M.d :=
  isHomogeneous_spell ..

lemma eval_polyChart (f : R →+* S) (x y : M.Tuple S) (c i) :
    eval₂Hom f (fun p => x p.1 * y p.2) (M.polyChart z c i) = M.formula (f z) c x y i := by
  rw [polyChart,eval_spell,formula]
  simp only [map_ink]
  rfl

end poly

namespace Shape

variable (b : M.Shape X)

abbrev Col (T : Table) := Fin T.2.length
abbrev square := box b.bundle b.bundle

def matrix (T : Table) (z : R) : M.Ix × Col T → (b.square ^ M.d).Section :=
  fun p => realize (exterior b.sections b.sections)
    (M.polyChart z (T.2.get p.2) p.1) (M.polyChart_hom ..)

variable {f : R →+* F} {x y : X.pt f} {v w : M.Tuple F}

lemma matrix_eval (hx : b.coords x v) (hy : b.coords y w) (p) :
    ((cross (b.frame hx) (b.frame hy)).pow M.d).coord (b.matrix T z p) =
      M.formula (f z) (T.2.get p.2) v w p.1 := by
  rw [← Total.read_eq,matrix,Total.read_realize]
  simp only [cross_coord,frame_coord]
  exact M.eval_polyChart ..

variable (h : M.Works T z)
include h

lemma matrix_generated : Generated (b.matrix T z) := by
  apply Generated.of_field
  rintro F _ f ⟨x,y⟩
  obtain ⟨v,hv⟩ := b.local_coords x
  obtain ⟨w,hw⟩ := b.local_coords y
  obtain ⟨c,hc,hn⟩ := h.cover f hv.ok hw.ok
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨(i,j),fun e => hi ((b.matrix_eval hv hw (i,j)).symm.trans ?_)⟩
  exact (congrArg _ e).trans (map_zero _)

def matrixPS : X.prod X ⟶ PS R (M.Ix × Col T) := Generated.toPS (b.matrix_generated h)

lemma matrix_coords (hx : b.coords x v) (hy : b.coords y w) :
    PS.Point.Coords ((b.matrixPS h).app f (x,y))
      (fun p => M.formula (f z) (T.2.get p.2) v w p.1) := by
  have hc := Generated.coords_toPS (b.matrix_generated h)
    ((cross (b.frame hx) (b.frame hy)).pow M.d)
  simp only [matrix_eval] at hc
  exact hc

lemma segre_matrix (hx : b.coords x v) (hy : b.coords y w)
    {u} (hu : M.Gives T (f z) v w u) :
    ∃ q : (X.prod (PS R (Col T))).pt f, b.coords q.1 u ∧
      b.segre.app _ q = (b.matrixPS h).app _ (x,y) := by
  have ok := ((h.coh f _ _ _ _).2.2 hu hu).1
  have aligned (c) (hc : c ∈ T.2) : ∃ a : F, M.formula (f z) c v w = a • u := by
    rcases eq_or_ne (M.formula (f z) c v w) 0 with e | ne
    · exact ⟨(0:F),e.trans (zero_smul _ _).symm⟩
    apply (align_iff ok.1).mp
    exact ((h.coh f _ _ _ _).2.2 ⟨hu.1,hu.2.1,ne,c,hc,rfl⟩ hu).2
  choose a e using fun j : Col T => aligned _ (List.get_mem _ j)
  have hs : Ideal.span (Set.range a) = ⊤ := by
    obtain ⟨c,hc,hn⟩ := h.cover f hu.1 hu.2.1
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    refine Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (Set.mem_range_self j)) (isUnit_iff_ne_zero.mpr fun eq => hn ?_)
    rw [e,eq,zero_smul]
  obtain ⟨p,hp⟩ := (b.exists_coords f _).mpr ok
  refine ⟨(p,PS.Point.mkPts a hs),hp,?_⟩
  apply (b.segre_coords hp (PS.Point.coords_mkPts a hs)).unique
  have hc := b.matrix_coords h hx hy
  simp only [e,Pi.smul_apply,smul_eq_mul] at hc
  simpa only [mul_comm] using hc

/-! ### Assembling the group -/

variable [IsDomain R]

def identity (g : R →+* S) : X.pt g :=
  X.map g rfl (b.point (.id R) _ h.spans h.lies)

lemma coords_identity (g : R →+* S) :
    b.coords (b.identity h g) (M.start T (g z)) := by
  rw [← map_start]
  exact (b.coords_point ..).map g rfl

lemma map_identity {S' : Type} [CommRing S'] {f₁ : R →+* S} {f₂ : R →+* S'}
    (i : S →+* S') (hi : i.comp f₁ = f₂) :
    X.map i hi (b.identity h f₁) = b.identity h f₂ := by
  subst f₂; rw [identity,X.map_map]; rfl

def zero : X ⟶ X where
  app g _ := b.identity h g
  naturality i hi _ := (b.map_identity h i hi).symm

variable [IsPrincipalIdealRing R] [Smooth X.scheme.hom]

lemma exists_diff :
    ∃ D : X.prod X ⟶ X,
      ∀ {F : Type} [Field F] {f : R →+* F} {x y : X.pt f} {v w u},
      b.coords x v → b.coords y w → M.Gives T (f z) v w u →
      b.coords (D.app _ (x,y)) u := by
  have := SmoothIntegral.reduced (X.prod X).scheme.hom
  obtain ⟨p,hp⟩ := lift_fields b.segre (b.matrixPS h) (by
    rintro F _ f ⟨x,y⟩
    obtain ⟨v,hv⟩ := b.local_coords x
    obtain ⟨w,hw⟩ := b.local_coords y
    obtain ⟨u,hu⟩ := h.gives f hv.ok hw.ok
    obtain ⟨q,-,e⟩ := b.segre_matrix h hv hw hu
    exact ⟨q,e⟩)
  refine ⟨p ≫ X.prodFst _,?_⟩
  intro F _ f x y v w u hv hw hu
  obtain ⟨q,hq,e⟩ := b.segre_matrix h hv hw hu
  rw [← hp] at e
  have : q = p.app _ (x,y) := b.segre.app_injective_of_mono _ e
  subst q; exact hq

def subtract := (b.exists_diff h).choose

def sub {g : R →+* S} (a c : X.pt g) := (b.subtract h).app _ (a,c)

lemma sub_coords (hx : b.coords x v) (hy : b.coords y w) :
    ∃ u, M.Gives T (f z) v w u ∧ b.coords (b.sub h x y) u := by
  obtain ⟨u,hu⟩ := h.gives f hx.ok hy.ok
  exact ⟨u,hu,(b.exists_diff h).choose_spec hx hy hu⟩

def neg {g : R →+* S} (a : X.pt g) := b.sub h (b.identity h _) a
def sum {g : R →+* S} (a c : X.pt g) := b.sub h a (b.neg h c)

def minus : X ⟶ X := Sch.prodLift (b.zero h) (𝟙 X) ≫ b.subtract h
def add : X.prod X ⟶ X :=
  Sch.prodLift (X.prodFst X) (X.prodSnd X ≫ b.minus h) ≫ b.subtract h

variable {g : R →+* S}

omit h [Smooth X.scheme.hom] in
include b in
private lemma app_ext [Smooth Y.scheme.hom]
    (s t : Y ⟶ X) (a : Y.pt g)
    (ht : ∀ {F : Type} [Field F] (f : R →+* F) (x : Y.pt f), s.app _ x = t.app _ x) :
    s.app _ a = t.app _ a := by
  have := b.proper
  have := SmoothIntegral.reduced Y.scheme.hom
  rw [ext_fields _ _ ht]

lemma sub_zero (a : X.pt g) : b.sub h a (b.identity h g) = a := by
  refine b.app_ext (Sch.prodLift (𝟙 X) (b.zero h) ≫ b.subtract h) (𝟙 X) a ?_
  intro F _ f x
  obtain ⟨v,hv⟩ := b.local_coords x
  obtain ⟨_,g,hs⟩ := b.sub_coords h hv (b.coords_identity h f)
  exact (hs.align hv).mp ((h.laws f _ 0 0 _ 0 0 0).1 g)

lemma sub_self (a : X.pt g) : b.sub h a a = b.identity h g := by
  refine b.app_ext (X.diagonal ≫ b.subtract h) (b.zero h) a ?_
  intro F _ f x
  obtain ⟨v,hv⟩ := b.local_coords x
  obtain ⟨_,g,hs⟩ := b.sub_coords h hv hv
  exact (hs.align (b.coords_identity h f)).mp ((h.laws f _ 0 0 _ 0 0 0).2.1 g)

lemma neg_neg (a : X.pt g) : b.neg h (b.neg h a) = a := by
  refine b.app_ext (b.minus h ≫ b.minus h) (𝟙 X) a ?_
  intro F _ f x
  obtain ⟨v,hv⟩ := b.local_coords x
  obtain ⟨_,g₁,hs₁⟩ := b.sub_coords h (b.coords_identity h f) hv
  obtain ⟨_,g₂,hs₂⟩ := b.sub_coords h (b.coords_identity h f) hs₁
  exact (hs₂.align hv).mp ((h.laws f _ 0 0 _ _ 0 0).2.2.1 g₁ g₂)

lemma sub_swap (a c d : X.pt g) :
    b.sub h (b.sub h a c) d = b.sub h (b.sub h a d) c := by
  let p := (X.prod X).prodFst X
  let q := (X.prod X).prodSnd X
  refine b.app_ext (Sch.prodLift (p ≫ b.subtract h) q ≫ b.subtract h)
    (Sch.prodLift (Sch.prodLift (p ≫ X.prodFst X) q ≫ b.subtract h)
      (p ≫ X.prodSnd X) ≫ b.subtract h) ((a,c),d) ?_
  rintro F _ f ⟨⟨x,y⟩,t⟩
  obtain ⟨_,hx⟩ := b.local_coords x
  obtain ⟨_,hy⟩ := b.local_coords y
  obtain ⟨_,ht⟩ := b.local_coords t
  obtain ⟨_,g₁,h₁⟩ := b.sub_coords h hx hy
  obtain ⟨_,g₂,h₂⟩ := b.sub_coords h h₁ ht
  obtain ⟨_,g₃,h₃⟩ := b.sub_coords h hx ht
  obtain ⟨_,g₄,h₄⟩ := b.sub_coords h h₃ hy
  exact (h₂.align h₄).mp ((h.laws f ..).2.2.2 g₁ g₂ g₃ g₄)

lemma sum_swap (a c : X.pt g) : b.sum h a c = b.sum h c a :=
  calc
    b.sum h a c = b.sub h (b.neg h (b.neg h a)) (b.neg h c) := by rw [neg_neg]; rfl
    _ = b.sub h (b.neg h (b.neg h c)) (b.neg h a) := b.sub_swap ..
    _ = b.sum h c a := by rw [neg_neg]; rfl

lemma sum_assoc (a c d : X.pt g) :
    b.sum h (b.sum h a c) d = b.sum h a (b.sum h c d) := by
  rw [sum_swap _ _ a c,sum_swap _ _ a (b.sum h c d)]
  exact b.sub_swap ..

@[instance_reducible]
def ops (f : R →+* S) : AddCommGroup (X.pt f) :=
  letI : Zero (X.pt f) := ⟨b.identity h f⟩
  letI : Add (X.pt f) := ⟨b.sum h⟩
  letI : Neg (X.pt f) := ⟨b.neg h⟩
  { zero_add := b.neg_neg h
    add_zero x := by
      change b.sub h x (b.sub h (b.identity h f) (b.identity h f)) = x
      rw [sub_self,sub_zero]
    add_comm := b.sum_swap h
    add_assoc := b.sum_assoc h
    neg_add_cancel x := b.sub_self h (b.neg h x)
    nsmul := nsmulRec
    zsmul := zsmulRec }

def group : GS R where
  pt := X.pt
  group := b.ops h
  map {_ _} _ _ {f g} i hi :=
    letI := b.ops h f
    letI := b.ops h g
    { toFun := X.map i hi
      map_zero' := b.map_identity h i hi
      map_add' x y := ((b.add h).naturality i hi (x,y)).symm }
  representable := X.representable

lemma matches_group : Matches (G := b.group h) b T z := by
  refine ⟨b.coords_identity h _, h.cover, ?_⟩
  intro F _ f x y v w u hv hw hu
  rw [sub_eq_add_neg]
  change b.coords (b.sub h x (b.neg h (b.neg h y))) _
  rw [neg_neg]
  exact (b.exists_diff h).choose_spec hv hw hu

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
