module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Spelling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

/-! # The shape cut out by a model -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open CategoryTheory BSD.Common

open AlgebraicGeometry

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {ι : Type}

lemma coords_scale {x : PS.Point ι S} {v} (hv : x.Coords v) (a : Sˣ) :
    x.Coords ((a:S) • v) := by
  have h : (a:S) • v = (fun i => (a⁻¹ • hv.frame).coord (x.coord i)) := by
    ext; simp [LineMod.Frame.coord_smul]
  rw [h]
  exact x.coords_frame _

lemma same_proj {x y : PS.Point ι S} {v w} (hv : x.Coords v) (hw : y.Coords w) :
    x = y ↔ ∃ a : Sˣ, v = (a:S) • w := by
  constructor
  · rintro rfl
    refine ⟨(hv.frame.ratio hw.frame)⁻¹, ?_⟩
    ext i
    simpa using LineMod.Frame.coord_smul (hv.frame.ratio hw.frame) hw.frame (x.coord i)
  · rintro ⟨a,rfl⟩; exact hv.unique (coords_scale hw _)

/-- A projective subscheme defined by the model equations.
Like `Display`, this keeps track of all scalar coordinates. -/
structure Shape (M : Data) (X : Sch R) where
  emb : X ⟶ PS R M.Ix
  closed : IsClosedImmersion emb.scheme.left
  image {S : Type} [CommRing S] (f : R →+* S) (v : M.Tuple S) :
    (∃ x, PS.Point.Coords (emb.app f x) v) ↔ Ideal.span (Set.range v) = ⊤ ∧ M.Lies v

namespace Shape

attribute [instance] Shape.closed

variable {X Y : Sch R} {M : Data} (b : M.Shape X)

include b in
lemma proper : IsProper X.scheme.hom := by
  rw [← Over.w b.emb.scheme]
  infer_instance

def bc (a : R →+* S) : M.Shape (X.bc a) where
  emb := b.emb.bc a
  closed := Sch.prop_bc _ _ b.closed a
  image f v := b.image (f.comp a) v

variable {f : R →+* S} {g : R →+* T}

def coords (x : X.pt f) (v : M.Tuple S) : Prop :=
  PS.Point.Coords (b.emb.app f x) v

lemma range_coords (f : R →+* S) (v : M.Tuple S) :
    (∃ x : X.pt f, b.coords x v) ↔ Ideal.span (Set.range v) = ⊤ ∧ M.Lies v := b.image ..

lemma local_coords [IsLocalRing S] (x : X.pt f) : ∃ v, b.coords x v :=
  let ⟨_,h⟩ := PS.Point.exists_inChart (b.emb.app f x)
  ⟨_,h.coords⟩

lemma injective (f : R →+* S) : Function.Injective (b.emb.app f) :=
  (Sch.mono_iff_app _).mp ((Sch.mono_scheme_iff _).mp (by infer_instance)) f

variable {b} {x y : X.pt f} {v w : M.Tuple S}

namespace coords
variable (h : b.coords x v)
include h

lemma map (i : S →+* T) (hi : i.comp f = g) : b.coords (X.map i hi x) (i ∘ v) := by
  rw [coords,b.emb.naturality]
  exact PS.Point.Coords.map h i

lemma spans : Ideal.span (Set.range v) = ⊤ := PS.Point.Coords.span h
lemma lies : M.Lies v := ((b.range_coords ..).mp ⟨_,h⟩).2

lemma same (hw : b.coords y w) : x = y ↔ ∃ a : Sˣ, v = (a:S) • w :=
  (b.injective f).eq_iff.symm.trans (same_proj h hw)

lemma unique (hy : b.coords y v) : x = y :=
  b.injective f (PS.Point.Coords.unique h hy)

lemma scale (a : Sˣ) : b.coords x ((a:S) • v) := coords_scale h a

end coords

variable {F : Type} [Field F] {f : R →+* F}
variable {x y : X.pt f} {v w : M.Tuple F}

lemma coords.ne (hv : b.coords x v) : v ≠ 0 := span_coords_iff.mp hv.spans

lemma coords.align (hv : b.coords x v) (hw : b.coords y w) :
    M.Align v w ↔ x = y :=
  (align_units hv.ne hw.ne).trans (hv.same hw).symm

lemma coords.aligned (hv : b.coords x v) (hw : w ≠ 0) (hal : M.Align w v) :
    b.coords x w := by
  obtain ⟨a,rfl⟩ := (align_units hw hv.ne).mp hal
  exact hv.scale _

/-- The point corresponding to coordinates. -/
def point (b : M.Shape X) (f : R →+* S) (v : M.Tuple S)
    (hs : Ideal.span (Set.range v) = ⊤) (h : M.Lies v) : X.pt f :=
  ((b.range_coords ..).mpr ⟨hs,h⟩).choose

lemma coords_point (b : M.Shape X) (f : R →+* S) (v : M.Tuple S) (hs) (h) :
    b.coords (b.point f v hs h) v :=
  ((b.range_coords ..).mpr ⟨hs,h⟩).choose_spec

end Shape

open LineBundle

variable (M : Data)

/-- Section cutting one equation. -/
private def sectionEq (e : Equation) : ((PS.hyperplane ℤ M.Ix)^e.1).Section :=
  realize (PS.coord ℤ) (M.polyEq e) (M.polyEq_hom e)

private lemma sectionEq_zero {f : ℤ →+* S} {x : (PS ℤ M.Ix).pt f} {v : M.Tuple S}
    (h : PS.Point.Coords x v) (e : Equation) :
    (M.sectionEq e).app x = 0 ↔ M.eval e v = 0 := by
  let u : (PS.hyperplane ℤ M.Ix).Total f := ⟨x,h.frame⟩
  have hu : (fun i => u.coord (PS.coord ℤ i)) = v := funext h.frame_coord
  have eh : u.read (M.sectionEq e) = M.eval e v := by
    rw [sectionEq,u.read_realize,hu]
    have : f = algebraMap ℤ S := Subsingleton.elim ..
    subst f
    exact M.eval_polyEq ..
  rw [← eh]
  rw [u.read_eq, Total.coord, LinearEquiv.map_eq_zero_iff]
  rfl

private lemma exists_emb (es : List Equation) :
    ∃ (X : Sch ℤ) (i : X ⟶ PS ℤ M.Ix), IsClosedImmersion i.scheme.left ∧
      ∀ {S : Type} [CommRing S] (f : ℤ →+* S) (v : M.Tuple S),
        (∃ x, PS.Point.Coords (i.app f x) v) ↔
        Ideal.span (Set.range v) = ⊤ ∧ ∀ e ∈ es, M.eval e v = 0 := by
  induction es with
  | nil =>
    refine ⟨_,𝟙 _, ?_, ?_⟩
    · rw [Sch.scheme_id,Over.id_left]
      infer_instance
    · intro S _ f v
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨fun ⟨_,h⟩ => h.span,fun h => ⟨_,PS.Point.coords_mkPts v h⟩⟩
  | cons e es ih =>
    obtain ⟨X,i,hi,h⟩ := ih
    let s := (M.sectionEq e).pull i
    refine ⟨s.zeroLocus,s.zeroι ≫ i,?_,?_⟩
    · rw [Sch.scheme_comp,Over.comp_left]
      infer_instance
    · intro S _ f v
      rw [List.forall_mem_cons,and_left_comm,← h f]
      constructor
      · rintro ⟨⟨x,hx⟩,hy⟩
        exact ⟨(M.sectionEq_zero hy e).mp hx,x,hy⟩
      · rintro ⟨he,x,hx⟩
        exact ⟨⟨x,(M.sectionEq_zero hx e).mpr he⟩,hx⟩

theorem exists_shape_int : ∃ X : Sch ℤ, Nonempty (M.Shape X) := by
  obtain ⟨X,i,c,h⟩ := M.exists_emb M.eqns
  exact ⟨X,⟨⟨i,c,h⟩⟩⟩

theorem exists_shape (R : Type) [CommRing R] : ∃ X : Sch R, Nonempty (M.Shape X) := by
  obtain ⟨_,⟨b⟩⟩ := M.exists_shape_int
  exact ⟨_,⟨b.bc (algebraMap ℤ R)⟩⟩

namespace Shape

variable {X : Sch R} {M : Data} (b : M.Shape X)

include b in
lemma cardinality {F : Type} [Field F] (f : R →+* F) :
    Nat.card (X.pt f) * Nat.card Fˣ =
      Nat.card {v : M.Tuple F // M.Lies v ∧ v ≠ 0} := by
  choose v hv using fun x : X.pt f => b.local_coords x
  let φ : X.pt f × Fˣ → _ := fun z =>
    (⟨_,((hv z.1).scale z.2).lies, ((hv z.1).scale z.2).ne⟩ :
      {v : M.Tuple F // M.Lies v ∧ v ≠ 0})
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_,?_⟩)
  · rintro ⟨x,a⟩ ⟨y,c⟩ h
    have e : (a:F) • v x = (c:F) • v y := congrArg Subtype.val h
    obtain rfl := ((hv x).scale a).unique (e.symm ▸ (hv y).scale c)
    exact Prod.ext rfl (Units.ext (smul_left_injective F (hv x).ne e))
  · rintro ⟨w,h,hne⟩
    obtain ⟨x,hx⟩ := (b.range_coords f w).mpr ⟨span_coords_iff.mpr hne,h⟩
    obtain ⟨a,ha⟩ := (hx.same (hv x)).mp rfl
    exact ⟨⟨x,a⟩,Subtype.ext ha.symm⟩

include b in
lemma count_eq {F : Type} [Field F] [Finite F] (f : R →+* F) :
    (Nat.card (X.pt f) : ℚ) = M.count F := by
  rw [count, ← b.cardinality f, Nat.cast_mul]
  have hF : 0 < Nat.card F := Nat.card_pos
  have hq : (Nat.card Fˣ : ℚ) = (Nat.card F : ℚ) - 1 := by
    rw [Nat.card_units,Nat.cast_sub hF,Nat.cast_one]
  have : (Nat.card Fˣ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Fˣ)).ne'
  rw [← hq,mul_div_cancel_right₀ _ this]

end Shape

end

/-! ### Comparison with displays -/

namespace Shape

variable {M : Data} {X : Sch ℚ} (b : M.Shape X) {A : AV ℚ} (D : M.Display A.spec)

/-- The shape with chosen coordinates corresponds to a point
of the abelian variety, independently of that choice.
Frames exist fpqc locally, so this defines a morphism. -/
private def graph : Sch.PartialGraph X A.space where
  rel f x y :=
    letI := f.toAlgebra
    ∃ v, b.coords x v ∧ D.coords y v
  uniq := by
    rintro S _ f x y z ⟨v,hv,hy⟩ ⟨w,hw,hz⟩
    let := f.toAlgebra
    exact (D.separates hy hz).mpr ((hv.same hw).mp rfl)
  map := by
    rintro S T _ _ f g i hi x y ⟨v,hv,hy⟩
    let := f.toAlgebra
    let := g.toAlgebra
    exact ⟨_,hv.map i hi,D.natural i hi hy⟩
  cover := by
    intro S _ f x
    obtain ⟨T,_,i,hi,⟨z,e⟩,hz⟩ :=
      (PS.hyperplane ℚ M.Ix).framesFpqcEpi (b.emb.app f x)
    change z = (PS ℚ M.Ix).map i rfl _ at hz
    rw [← b.emb.naturality] at hz
    subst z
    have h : b.coords (X.map i rfl x) _ := PS.Point.coords_frame _ e
    let := (i.comp f).toAlgebra
    obtain ⟨y,hy⟩ := (D.image _).mpr ⟨h.spans,h.lies⟩
    exact ⟨T,_,i,hi,y,_,h,hy⟩

private lemma graph_bijective {S : Type} [CommRing S] [IsLocalRing S] (f : ℚ →+* S) :
    Function.Bijective ((b.graph D).hom.app f) := by
  let := f.toAlgebra
  have forward (x : X.pt f) (v) (h : b.coords x v) :
      D.coords ((b.graph D).hom.app f x) v := by
    obtain ⟨y,hy⟩ := (D.image v).mpr ⟨h.spans,h.lies⟩
    exact ((b.graph D).hom_app ⟨v,h,hy⟩).symm ▸ hy
  constructor
  · intro x x' eq
    obtain ⟨v,hv⟩ := b.local_coords x
    obtain ⟨w,hw⟩ := b.local_coords x'
    exact (hv.same hw).mpr ((D.separates (forward x v hv) (forward x' w hw)).mp eq)
  · intro y
    obtain ⟨v,hv⟩ := D.exists_local y
    obtain ⟨x,hx⟩ := (b.range_coords f v).mpr ((D.image v).mp ⟨_,hv⟩)
    exact ⟨x,(b.graph D).hom_app ⟨v,hx,hv⟩⟩

include b D in
theorem iso_display : Nonempty (X ≅ A.space) := by
  let u := (b.graph D).hom
  have mono : Mono u := by
    apply (Sch.mono_iff_app u).mpr
    intro S _ f x y e
    apply Sch.pt_ext_local
    intro T _ _ i
    apply (b.graph_bijective D _).injective
    rw [u.naturality, u.naturality, e]
  have : IsProper (u.scheme.left ≫ A.space.scheme.hom) := by rw [Over.w]; exact b.proper
  have : IsClosedImmersion u.scheme.left := by
    rw [IsClosedImmersion.iff_isProper_and_mono,Sch.mono_scheme_iff]
    exact ⟨IsProper.of_comp _ A.space.scheme.hom,mono⟩
  have : Surjective u.scheme.left := Sch.surjective_of_ac _ fun f => (b.graph_bijective D f).2
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.space.scheme.hom
  have : IsIso u := (Sch.isIso_scheme_iff _).mp
    (isIso_of_isClosedImmersion_of_surjective _)
  exact ⟨asIso u⟩

end Shape

private lemma Shape.fp {M : Data} {X : Sch ℤ} (b : M.Shape X) : X.FP := by
  have := b.proper
  exact ⟨by infer_instance,by infer_instance,by infer_instance⟩

variable {M : Data}

/-- A display gives a genuine projective model; this is where
we may transition from a combinatorial description of coordinates
to the geometry of reduction and point counts. -/
theorem Displays.presentation {A : AV ℚ} (h : M.Displays A.spec) :
    ∃ X : Sch ℤ, IsProper X.scheme.hom ∧ X.FP ∧
      Nonempty (X.bc (algebraMap ℤ ℚ) ≅ A.space) ∧
      ∀ (F : Type) [Field F] [Finite F], (Nat.card (X.pts F) : ℚ) = M.count F := by
  obtain ⟨D⟩ := h
  obtain ⟨X,⟨b⟩⟩ := M.exists_shape_int
  exact ⟨X,b.proper,b.fp,(b.bc _).iso_display D,fun _ _ _ => b.count_eq _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
