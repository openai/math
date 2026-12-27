module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Through
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FieldImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DefinitionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Abundant auxiliary curves over ℚ

A probe is a smooth, geometrically integral affine scheme over ℚ with two
marked rational points. Taking products gives one probe for a finite list
of pairs. We then map an affine curve to the probe so that its two marked
points map to those of the probe.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Trips
open CategoryTheory AlgebraicGeometry Sch Plate Ripple

abbrev GeomInt (X : Sch ℚ) := GeometricallyIntegral X.scheme.hom

local notation "Ω" => Qbar

abbrev base (X : Sch ℚ) := X.bc (algebraMap ℚ Ω)

abbrev basept (X : Sch ℚ) (x : X.pts ℚ) : (base X).pts Ω :=
  X.extend ℚ Ω x


structure Probe where
  X : Sch ℚ
  sm : Smooth X.scheme.hom
  affine : IsAffineHom X.scheme.hom
  geom : GeomInt X
  a : X.pts ℚ
  b : X.pts ℚ

namespace Probe

attribute [instance] sm affine

variable {X Y Z : Sch ℚ}

theorem geom_prod (P Q : Probe) : GeomInt (P.X.prod Q.X) := by
  let f := prodFst P.X Q.X
  have : Smooth f.scheme.left := prodFst_prop _ Q.sm
  have : GeometricallyIntegral f.scheme.left := prodFst_prop _ Q.geom
  have := P.geom
  rw [GeomInt, ← Over.w f.scheme]
  exact GS.geomInt_comp _ _

abbrev pair (P Q : Probe) : Probe := by
  let f := prodFst P.X Q.X
  have : Smooth f.scheme.left := prodFst_prop _ Q.sm
  have : IsAffineHom f.scheme.left := prodFst_prop _ Q.affine
  refine ⟨_,?_,?_,geom_prod P Q,(P.a,Q.a),(P.b,Q.b)⟩ <;>
    rw [← Over.w f.scheme] <;> infer_instance

abbrev over (f : X ⟶ Y) : base X ⟶ base Y := f.bc (algebraMap ℚ Ω)

lemma mapped (f : X ⟶ Y) {x : X.pts ℚ} {y} (h : f.onPts _ x = y) :
    (over f).onPts _ (basept _ x) = basept _ y := by
  subst y
  exact f.naturality _ _ _

/-! ### Shrinking probes -/

theorem pair_affine {W : Scheme.{0}} (U V : W.Opens) {x y : W}
    (h : IsAffineOpen U) (xU : x ∈ U) (yU : y ∈ U)
    (hx : x ∈ V) (hy : y ∈ V) :
    ∃ U : W.Opens, IsAffineOpen U ∧ U ≤ V ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨f,df,fx⟩ := h.exists_basicOpen_le (V:=V) ⟨x,hx⟩ xU
  obtain ⟨g,dg,gy⟩ := h.exists_basicOpen_le (V:=V) ⟨y,hy⟩ yU
  by_cases fy : y ∈ W.basicOpen f
  · exact ⟨_,h.basicOpen _,df,fx,fy⟩
  by_cases gx : x ∈ W.basicOpen g
  · exact ⟨_,h.basicOpen _,dg,gx,gy⟩
  refine ⟨_,h.basicOpen _,(W.basicOpen_add_le f g).trans (sup_le df dg),?_,?_⟩
  · rw [← W.evaluation_ne_zero_iff_mem_basicOpen x xU] at gx ⊢
    rw [map_add,not_not.mp gx,add_zero]
    exact (W.evaluation_ne_zero_iff_mem_basicOpen x xU _).mpr fx
  · rw [← W.evaluation_ne_zero_iff_mem_basicOpen y yU] at fy ⊢
    rw [map_add,not_not.mp fy,zero_add]
    exact (W.evaluation_ne_zero_iff_mem_basicOpen y yU _).mpr gy

theorem via_open (g : GeomInt X) (s : Smooth X.scheme.hom) (N : X.OpenSub) (aff : N.obj.Aff)
    {a b : X.pts ℚ} (ha : X.support a ∈ N.opens) (hb : X.support b ∈ N.opens) :
    ∃ (P : Probe) (i : P.X ⟶ X), i.onPts _ P.a = a ∧ i.onPts _ P.b = b ∧
      Set.range i.scheme.left = N.opens := by
  let x : N.obj.pts ℚ := ⟨a,(N.contains_local _).mpr ha⟩
  let y : N.obj.pts ℚ := ⟨b,(N.contains_local _).mpr hb⟩
  have : Nonempty N.obj.scheme.left := ⟨N.obj.support x⟩
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.scheme.hom
  have := isIntegral_of_isOpenImmersion N.ι.scheme.left
  have := GeomConn.of_section _ _ ((N.obj.probe_over x).trans spMap_id)
  have sm : Smooth N.obj.scheme.hom := by
    rw [← Over.w N.ι.scheme]
    infer_instance
  have : IsAffine N.obj.scheme.left := (aff_iff_model N.obj.model).mp aff
  exact ⟨⟨_,sm,isAffineHom_of_isAffine _, SmoothIntegral.geomIntegral _,x,y⟩,N.ι,rfl,rfl,N.range_ι⟩

local instance : IsAlgClosure ℚ Ω := by
  exact AlgebraicClosure.instIsAlgClosure ℚ

abbrev down (X : Sch ℚ) := X.bcProj (algebraMap ℚ Ω)

theorem closed_down : IsClosedMap (down X) := by
  have : IsIntegralHom (spMap (algebraMap ℚ Ω)) :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R:=ℚ) (A:=Ω))
  have : IsIntegralHom (down X) :=
    MorphismProperty.of_isPullback (X.isPullback_bc _).flip this
  exact (down X).isClosedMap

theorem down_unique (a : X.pts ℚ) (y : (base X).scheme.left)
    (h : down X y = X.support a) :
    (base X).support (basept _ a) = y := by
  obtain ⟨K,_,f,x,rfl⟩ := exists_support_field y
  have e : (base X).map f rfl (basept _ a) = x :=
    (X.map_map (algebraMap ℚ Ω) rfl f rfl a).trans
      (eq_of_support_rational _ (h.symm.trans (support_bc _ _ x)))
  rw [← e, support_map]

theorem shrink (geom : GeomInt X) (sm : Smooth X.scheme.hom) (an : X.AffineNbhd)
    (u v : X.pts ℚ) (W : Set (base X).scheme.left)
    (openW : IsOpen W) (ha : (base X).support (basept _ u) ∈ W)
    (hb : (base X).support (basept _ v) ∈ W) :
    ∃ (Q : Probe) (i : Q.X ⟶ X), i.onPts _ Q.a = u ∧ i.onPts _ Q.b = v ∧
      Set.range (over i).scheme.left ⊆ W := by
  let V : X.scheme.left.Opens := ⟨(down X '' Wᶜ)ᶜ,
    (closed_down _ openW.isClosed_compl).isOpen_compl⟩
  have into (a : X.pts ℚ) (h : (base X).support (basept _ a) ∈ W) :
      X.support a ∈ V := by
    rintro ⟨y,hy,e⟩
    exact hy (down_unique a y e ▸ h)
  obtain ⟨G,g,h⟩ := an _ (Set.toFinite {X.support u,X.support v})
  obtain ⟨U,aff,le,a,b⟩ := pair_affine G.opens V (G.aff_iff_isAffineOpen.mp g)
    (h (by simp)) (h (by simp)) (into u ha) (into v hb)
  let N := OpenSub.ofOpens U
  rw [← OpenSub.opens_ofOpens U] at a b aff le
  obtain ⟨Q,i,ia,ib,r⟩ := via_open geom sm N
    (N.aff_iff_isAffineOpen.mpr aff) a b
  refine ⟨Q,i,ia,ib,?_⟩
  rintro x ⟨y,rfl⟩
  by_contra h
  exact le (r.le (Set.mem_range_self (down Q.X y)))
    ⟨_,h, congrArg (fun f : (base Q.X).scheme.left ⟶ _ ↦ f y)
      (isPullback_bcProj i (algebraMap ℚ Ω)).w⟩

/-! ### Reaching a pair of points of E over kbar -/

public lemma open_lift {R : Type} [CommRing R] {X Y Z : Sch R} (i : Z ⟶ Y) (f : X ⟶ Y)
    (op : IsOpenImmersion i.scheme.left)
    (h : Set.range f.scheme.left ⊆ Set.range i.scheme.left) :
    ∃ g, g ≫ i = f := by
  obtain ⟨u,hu⟩ := Sch.exists_natHom (IsOpenImmersion.lift _ _ h)
    (by rw [← Over.w i.scheme, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  refine ⟨u, (Sch.toOver R).map_injective ?_⟩
  rw [Functor.map_comp]
  ext1
  change u.scheme.left ≫ i.scheme.left = _
  rw [hu, IsOpenImmersion.lift_fac]
  rfl

abbrev pos {Z : QP Ω} := Z.trivialHomEquiv

def Fits {Z : QP Ω} (S : Stop Z) (u v : X.pts ℚ) : Prop :=
  ∃ g : base X ⟶ S.X.space,
    g.onPts _ (basept _ u) = pos S.x ∧ g.onPts _ (basept _ v) = pos S.y

lemma Fits.pull {Z : QP Ω} {S : Stop Z} {u v : X.pts ℚ} {a b : Y.pts ℚ}
    (h : Fits S u v) (i : Y ⟶ X) (hu : i.onPts _ a = u) (hv : i.onPts _ b = v) :
    Fits S a b :=
  let ⟨g,x,y⟩ := h
  ⟨over i ≫ g, (congrArg (g.onPts _) (mapped i hu)).trans x,
    (congrArg (g.onPts _) (mapped i hv)).trans y⟩


lemma reach_av {Z : QP Ω} (S : Stop Z) (A : GS ℚ) [A.IsAV] (u v : A.space.pts ℚ)
    (f : base A.space ⟶ Z.space)
    (hu : f.onPts _ (basept _ u) = pos (S.x ≫ S.π))
    (hv : f.onPts _ (basept _ v) = pos (S.y ≫ S.π)) :
    ∃ P : Probe, Fits S P.a P.b := by
  let j := S.π.hom
  have : IsOpenImmersion j.scheme.left := S.op
  have inW (p : A.space.pts ℚ) (z) (e : f.app _ (basept _ p) = j.app _ z) :
      f.scheme.left ((base _).support (basept _ p)) ∈ Set.range j.scheme.left :=
    ⟨S.X.space.support z, by rw [← support_app, ← support_app, e]⟩
  obtain ⟨P,i,a,b,w⟩ := shrink
    (inferInstanceAs (GeometricallyIntegral A.scheme.hom))
    (inferInstanceAs (Smooth A.scheme.hom))
    A.affineNbhd u v _ (j.scheme.left.isOpenEmbedding.isOpen_range.preimage f.scheme.left.continuous)
    (inW u (pos S.x) hu) (inW v (pos S.y) hv)
  obtain ⟨g,r⟩ := open_lift j (over i ≫ f) this (by
    rw [scheme_comp, Over.comp_left]; rintro _ ⟨y,rfl⟩; exact w ⟨y,rfl⟩)
  have mono := (mono_scheme_iff j).mp inferInstance
  refine ⟨P,g, (mono_iff_app j).mp mono _ ?_, (mono_iff_app j).mp mono _ ?_⟩ <;>
    rw [← comp_app, r]
  · exact (congrArg (f.onPts _) (mapped i a)).trans hu
  · exact (congrArg (f.onPts _) (mapped i b)).trans hv

variable {E : EC ℚ}

abbrev StopE (E : EC ℚ) := Stop (E.qp.bc (placeQ ()))

abbrev threshold (S : StopE E) : IntermediateField ℚ Ω :=
  E.definitionField (pos (S.x ≫ S.π) : E.pts Ω) ⊔
  E.definitionField (pos (S.y ≫ S.π) : E.pts Ω)

/-- Probe through the two points inside a restriction of scalars. -/
lemma reach (S : StopE E) (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K]
    (h : threshold S ≤ K) :
    ∃ P : Probe, Fits S P.a P.b := by
  let H := E.toGS.bc (algebraMap ℚ K)
  let A := H.res ℚ
  have : A.IsAV := H.res_isAV ℚ
  let u : A.space.HomOver E.space K := (H.resEval ℚ).space
  let f : base A.space ⟶ base E.space := u.extendOver Ω
  have ev (p : E.pts Ω) (d : E.definitionField p ≤ K) :
      ∃ x, f.onPts _ (basept _ x) = p := by
    obtain ⟨y,rfl⟩ := (E.exists_extend_iff p K).mpr d
    obtain ⟨x,rfl⟩ := (H.resPts ℚ).surjective y
    have e := u.extendOver_naturality (T:=Ω) (A.space.extend ℚ K x)
    rw [Sch.extend_extend] at e
    exact ⟨x,e⟩
  obtain ⟨a,ha⟩ := ev _ (le_sup_left.trans h)
  obtain ⟨b,hb⟩ := ev _ (le_sup_right.trans h)
  exact reach_av S A a b f ha hb

lemma enough (l : List (StopE E)) :
    ∃ K : IntermediateField ℚ Ω, FiniteDimensional ℚ K ∧ ∀ S ∈ l, threshold S ≤ K := by
  induction l with
  | nil => exact ⟨⊥,inferInstance,by simp⟩
  | cons S l ih =>
    obtain ⟨K,_,ok⟩ := ih
    refine ⟨threshold S ⊔ K,inferInstance,fun T h => ?_⟩
    rcases List.mem_cons.mp h with rfl|ht
    · exact le_sup_left
    · exact (ok T ht).trans le_sup_right

lemma product (l : List (StopE E)) (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K]
    (h : ∀ S ∈ l, threshold S ≤ K) :
    ∃ P : Probe, ∀ S ∈ l, Fits S P.a P.b := by
  classical
  induction l with
  | nil =>
    have := trivial_isIso (R:=ℚ)
    exact ⟨⟨Sch.trivial ℚ,inferInstance,inferInstance, GS.geomInt_iso _,⟨⟩,⟨⟩⟩, by simp⟩
  | cons S l ih =>
    obtain ⟨Q,q⟩ := ih (fun T k => h _ (.tail _ k))
    by_cases old : S ∈ l
    · exact ⟨Q,fun T m => q T ((List.mem_cons.mp m).elim (· ▸ old) id)⟩
    obtain ⟨P,p⟩ := reach S K (h S (.head _))
    refine ⟨P.pair Q, fun T ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|k
    · exact p.pull (prodFst ..) rfl rfl
    · exact (q T k).pull (prodSnd ..) rfl rfl

open scoped Analytic

public theorem sliceable (E : EC ℚ) : Sliceable (E.qp.bc (placeQ ())) := by
  intro l
  obtain ⟨K,_,big⟩ := enough l
  obtain ⟨P,fits⟩ := product l K big
  have := P.geom
  have := isAffine_of_isAffineHom P.X.scheme.hom
  let e := algebraMap ℚ ℂ
  have := GS.geomConn_of_geomInt P.X.scheme.hom
  have := P.X.connected_pt e
  have := P.X.pathConnected_pt e
  obtain ⟨C,hC,x,y,_,f,_,hx,hy,_,_,_,-,ne,-⟩ :=
    Journey.throughPaths P.X e P.a P.b (P.X.map (algebraMap _ _) rfl P.a)
      (by rw [Sch.map_map]; exact P.X.map_id _)
      (fun _ : Unit => .mk (PathConnectedSpace.somePath ..))
  let V := QP.ofAffine C (isAffine_of_isAffineHom C.scheme.hom) inferInstance
  have : V.AffCurve := hC
  refine ⟨⟨V,V.seat x,V.seat y, fun g => ne (V.trivialHomEquiv.symm.injective g)⟩, fun S m => ?_⟩
  obtain ⟨g,h,k⟩ := (fits S m).pull f hx hy
  exact ⟨⟨g⟩, pos.injective h, pos.injective k⟩

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Trips
