module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Wing
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Local horizontal equation for relative classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace GM
open Topology Function Sheaf Set

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    {A : Sheaf X} {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf W}
    {f : CMap Y X} {g : CMap Z Y}
    {p : CMap W X} {q : CMap Z W}
    {U V S : Set X}

/-! ## Convenient restriction notation -/

lemma hyper_comp (u : A.Map f B) (v : B.Map g C) (x) :
    (v.comp u).RΓ.H x = v.RΓ.H (u.RΓ.H x) := by
  rw [Map.RΓ_comp, DG.Hom.H_comp]
  rfl

lemma hyper_square (u : A.Map f B) (v : B.Map g C)
    (u' : A.Map p D) (v' : D.Map q C) (e : ∀ z, f (g z) = p (q z))
    (h : ∀ z a, v z (u (g z) a) = v' z (u' (q z) (A.move (e z) a))) (x) :
    v.RΓ.H (u.RΓ.H x) = v'.RΓ.H (u'.RΓ.H x) :=
  DG.Hom.H_comm (Map.RΓ_comm' u v u' v' e h) _

abbrev withinMap (f : CMap Y X) (h : range f ⊆ U) : CMap Y U :=
  ⟨fun y => ⟨f y, h ⟨y,rfl⟩⟩, f.continuous.subtype_mk _⟩

def limitMap (A : Sheaf X) (f : CMap Y X) (h : range f ⊆ U) :
    (A.restrict U).Map (withinMap f h) (A.pull f) :=
  (A.toPull f).factor (.subtype U) _

def lim (A : Sheaf X) (f : CMap Y X) (h : range f ⊆ U) :
    (A.restrict U).RΓ.H.Hom (A.pull f).RΓ.H :=
  (limitMap A f h).RΓ.H

def cutMap (A : Sheaf X) (h : V ⊆ U) :
    (A.restrict U).Map (.inclusion h) (A.restrict V) :=
  limitMap A (.subtype V) (by rintro _ ⟨⟨_,m⟩,rfl⟩; exact h m)

def cut (A : Sheaf X) (h : V ⊆ U) :
    (A.restrict U).RΓ.H.Hom (A.restrict V).RΓ.H :=
  (cutMap A h).RΓ.H

lemma lim_cut (A : Sheaf X) (h : V ⊆ U) (k : range f ⊆ V) (x) :
    lim A f k (cut A h x) = lim A f (k.trans h) x :=
  (hyper_comp (cutMap A h) (limitMap A f k) x).symm

lemma lim_pull (A : Sheaf X) (h : range f ⊆ U) (x) :
    lim A f h ((A.toPull (.subtype U)).RΓ.H x) = (A.toPull f).RΓ.H x :=
  (hyper_comp (A.toPull (.subtype U)) (limitMap A f h) x).symm

lemma cut_compare (A : Sheaf X) (h : V ⊆ U) (x) :
    cut A h ((A.RCompare U).H x) = (A.RCompare V).H ((A.R.resOn h).H x) := by
  have e (s) := (A.id.RCompare_RΓOn (show MapsTo (CMap.id X) V U from h) s).symm
  simp only [Map.RΓOn,Map.R_id] at e
  exact DG.Hom.H_comm e x

lemma lim_image (A : Sheaf X) (hf : IsEmbedding f) :
    Bijective (lim A f (Subset.refl _)) :=
  DG.Hom.qi_of_bijective _ (Map.Bijective.RΓ_of_homeo
    (show (limitMap A f (Subset.refl _)).Bijective from fun _ => bijective_id)
    hf.toHomeomorph.isHomeomorph)

/-! ## Tautness -/

structure Taut (X : Type) [TopologicalSpace X] : Prop where
  qi (A : Sheaf X) (U : Set X) : (A.RCompare U).QI
  surj (A : Sheaf X) (U : Set X) : Surjective (A.R.res U)

namespace Taut

lemma vanishing (o : IsOpen U) (h : S ⊆ U) (s : A.ΓOn U) (e : A.resOn h s = 0) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ ∃ v : V ⊆ U, A.resOn v s = 0 := by
  let W := {x : U | s x = 0}
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx => (s.good x).eq_zero hx
  refine ⟨_, o.isOpenMap_subtype_val W ow, ?_, ?_, ?_⟩
  · intro x hx
    have := DFunLike.congr_fun e ⟨x,hx⟩
    exact ⟨⟨x, h hx⟩, this, rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.prop
  · apply Sheaf.Γ.ext
    rintro ⟨_,x,hx,rfl⟩
    exact hx

variable (t : Taut X)
include t

lemma zero_on (hf : IsEmbedding f) (o : IsOpen U) (h : range f ⊆ U)
    (x : (A.restrict U).RΓ.H) (e : lim A f h x = 0) :
    ∃ V, IsOpen V ∧ range f ⊆ V ∧ ∃ v : V ⊆ U, cut A v x = 0 := by
  have e' : cut A h x = 0 := (lim_image A hf).1 (by rw [lim_cut, e, map_zero])
  obtain ⟨x,rfl⟩ := (t.qi A U).2 x
  obtain ⟨s,hs,rfl⟩ := DG.exists_cl _ x
  rw [cut_compare, map_eq_zero_iff _ (t.qi _ _).1, DG.Hom.H_cl,
    DG.cl_eq_zero] at e'
  obtain ⟨b,db⟩ := e'
  obtain ⟨b,rfl⟩ := t.surj _ _ b
  obtain ⟨V,ov,hv,v,ev⟩ := vanishing o h ((A.RΓOn U).d (A.R.res U b) - s) (by
    rw [map_sub, ← DG.Hom.d_apply₀, resOn_res, db, sub_self])

  refine ⟨V,ov,hv,v,?_⟩
  rw [cut_compare, map_eq_zero_iff _ (t.qi _ _).1, DG.Hom.H_cl, DG.cl_eq_zero]
  rw [map_sub, ← DG.Hom.d_apply₀, sub_eq_zero] at ev
  exact ⟨_, ev⟩

lemma extend (hf : IsEmbedding f) (o : IsOpen U) (h : range f ⊆ U)
    (x : (A.pull f).RΓ.H) :
    ∃ V ⊆ U, IsOpen V ∧ ∃ (v : range f ⊆ V), ∃ y, lim A f v y = x := by
  obtain ⟨x,rfl⟩ := (lim_image A hf).2 x
  obtain ⟨x,rfl⟩ := (t.qi A _).2 x
  obtain ⟨s,hs,rfl⟩ := DG.exists_cl _ x
  obtain ⟨s,rfl⟩ := t.surj _ _ s
  obtain ⟨V,ov,v,vu,ev⟩ := vanishing o h (A.R.res U (A.RΓ.d s)) (by
    rw [resOn_res, ← DG.Hom.d_apply₀]; exact hs)
  rw [resOn_res, ← DG.Hom.d_apply₀] at ev
  refine ⟨V,vu,ov,v,(A.RCompare V).H (DG.cl _ _ ev),?_⟩
  rw [← lim_cut A v (Subset.refl _), cut_compare, DG.Hom.H_cl]
  rfl

lemma extend_constant {M : Type} [AddCommGroup M] (hf : IsEmbedding f)
    (o : IsOpen U) (h : range f ⊆ U) (x : (constant Y M).RΓ.H) :
    ∃ V ⊆ U, IsOpen V ∧ ∃ (v : range f ⊆ V), ∃ y,
      (constantMove M (withinMap f v)).RΓ.H y = x := by
  obtain ⟨x,rfl⟩ := (DG.Hom.qi_of_bijective _
    (show (constantMove M f).adjoint.Bijective from fun _ => bijective_id).RΓ).2 x
  obtain ⟨V,v,ov,hv,y,rfl⟩ := t.extend hf o h x
  refine ⟨V,v,ov,hv,(constantMove M (.subtype V)).adjoint.RΓ.H y,?_⟩
  exact hyper_square (constantMove M (.subtype V)).adjoint (constantMove M (withinMap f hv)) (limitMap _ f hv)
    (constantMove M f).adjoint (fun _ => rfl) (fun _ _ => rfl) _

end Taut

/-! ## Inducting local properties -/

structure Test (A : Sheaf X) (f : CMap Y X) where
  holds {U : Set X} (o : IsOpen U) (h : range f ⊆ U) (x : (A.restrict U).RΓ.H) : Prop
  cut_iff {U V : Set X} {o : IsOpen U} {o' : IsOpen V} {v : V ⊆ U} {h : range f ⊆ V} {x} :
    holds o' h (cut A v x) ↔ holds o (h.trans v) x
  zero {U : Set X} {o : IsOpen U} {h} : holds o h 0
  add {U : Set X} {o : IsOpen U} {h x y} : holds o h x → holds o h y → holds o h (x+y)

namespace Test

variable (P : Test A f)

def Reaches (x : (A.pull f).RΓ.H) : Prop :=
  ∃ U o h y, P.holds (U:=U) o h y ∧ lim A f h y = x

lemma reaches_zero : P.Reaches 0 :=
  ⟨_,isOpen_univ,subset_univ _,0,P.zero,map_zero _⟩

lemma reaches_add {x y} (hx : P.Reaches x) (hy : P.Reaches y) : P.Reaches (x+y) := by
  obtain ⟨U,o,h,x,hx,rfl⟩ := hx
  obtain ⟨V,o',h',y,hy,rfl⟩ := hy
  refine ⟨_,o.inter o',subset_inter h h',cut A inter_subset_left x + cut A inter_subset_right y,
    P.add ((P.cut_iff (o:=o)).mpr hx) ((P.cut_iff (o:=o')).mpr hy), ?_⟩
  rw [map_add, lim_cut, lim_cut]

lemma holds_of_reaches (t : Taut X) (hf : IsEmbedding f) (o : IsOpen U)
    (h : range f ⊆ U) (x) (hx : P.Reaches (lim A f h x)) : P.holds o h x := by
  obtain ⟨V,o',h',y,hy,e⟩ := hx
  obtain ⟨S,os,hs,s,eq⟩ := t.zero_on hf (o.inter o') (subset_inter h h')
    (cut A inter_subset_left x - cut A inter_subset_right y)
    (by rw [map_sub, lim_cut, lim_cut, e, sub_self])
  rw [map_sub, sub_eq_zero] at eq
  have hy' : P.holds (o.inter o') (subset_inter h h') (cut A inter_subset_right y) :=
    (P.cut_iff (o:=o')).mpr hy
  rw [← P.cut_iff (o':=os) (h:=hs) (v:=s), ← eq, P.cut_iff (o:=o.inter o'),
    P.cut_iff (o:=o)] at hy'
  exact hy'

end Test
end GM
end BSD.Plate

namespace BSD.Plate

namespace GM

open Sheaf Set Filter Topology

variable {X : Type} [TopologicalSpace X] {A : Sheaf X}
    [∀ x, Module ℂ (A.stalk x)]
    {U : Set ℂ} {Y : U → Type} [∀ z, TopologicalSpace (Y z)]
    {j : ∀ z, CMap (Y z) X}
    {B : ∀ z, Sheaf (Y z)}
    [∀ z y, Module ℂ ((B z).stalk y)] [∀ z, (B z).Linear ℂ]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Specialization context. -/
structure Horizon (w : Wing A) (j : ∀ z, CMap (Y z) X)
    (B : ∀ z, Sheaf (Y z)) where
  ev : ∀ z, w.Q.Map (j z) (B z)
  base : ∀ z, (constant (Y z) ℂ).Hom (B z)
  persist {b S} : IsOpen S → range (j b) ⊆ S →
    ∀ᶠ z : U in 𝓝 b, range (j z) ⊆ S

namespace Horizon

variable {w : Wing A}
    (H : Horizon w j B) (L : ∀ z, (B z).RΓ.H →ₗ[ℂ] V)
    {b : U} {S : Set X}

/-- Constant-coefficient classes specialize locally constantly. -/
def Flat : Prop :=
  ∀ {b : U} {S : Set X}, IsOpen S → ∀ (h : range (j b) ⊆ S) x,
    ∀ᶠ z : U in 𝓝 b, ∀ hz,
      L z ((H.base z).RΓ.H ((constantMove ℂ (withinMap (j z) hz)).RΓ.H x)) =
        L b ((H.base b).RΓ.H ((constantMove ℂ (withinMap (j b) h)).RΓ.H x))

def period (z : U) (x : (w.Q.pull (j z)).RΓ.H) : V :=
  L z ((H.ev z).adjoint.RΓ.H x)

/-- Local horizontal equation on a class defined near the fiber.
Derivatives are computed on the fiber. -/
def Good (h : range (j b) ⊆ S) (x : (w.Q.restrict S).RΓ.H) : Prop :=
  ∃ f : ℂ → V, AnalyticAt ℂ f (b:ℂ) ∧
    HasDerivAt f (H.period L b ((w.pull (j b)).δ (lim w.Q (j b) h x))) (b:ℂ) ∧
    ∀ᶠ z : U in 𝓝 b, ∀ hz, f z = H.period L z (lim w.Q (j z) hz x)

def test (b : U) : Test w.Q (j b) where
  holds _ := H.Good L
  cut_iff {S T _ o v h x} := by
    constructor
    · rintro ⟨f,a,d,e⟩
      rw [lim_cut] at d
      refine ⟨f,a,d,?_⟩
      filter_upwards [H.persist o h, e] with z hz ez _
      rw [ez hz, lim_cut]
    · rintro ⟨f,a,d,e⟩
      refine ⟨f,a,by rwa [lim_cut],?_⟩
      filter_upwards [e] with z ez hz
      rw [lim_cut, ez]
  zero := by
    exact ⟨fun _ => 0, analyticAt_const,
      by simp [period, hasDerivAt_const], .of_forall fun _ _ => by simp [period]⟩
  add := by
    rintro _ _ _ _ _ ⟨f,a,d,e⟩ ⟨g,A,D,E⟩
    refine ⟨f+g,a.add A,?_,?_⟩
    · simpa [period] using d.add D
    filter_upwards [e,E] with z ez Ez hz
    simp [ez hz, Ez hz, period]

/-- On the fiber at z the map m specializes to a scalar multiple of
the unit. -/
def Scalar (m : (constant S ℂ).Hom (w.Q.restrict S)) (z : U)
    (h : range (j z) ⊆ S) (a : ℂ) : Prop :=
  ∀ y c, H.ev z y (m (withinMap (j z) h y) c) = a • H.base z y c

lemma period_scalar {m : (constant S ℂ).Hom (w.Q.restrict S)} {z h a}
    (s : H.Scalar m z h a) (x) :
    H.period L z (lim w.Q (j z) h (m.RΓ.H x)) =
      a • L z ((H.base z).RΓ.H ((constantMove ℂ (withinMap (j z) h)).RΓ.H x)) := by
  let v := (H.ev z).adjoint.comp (limitMap w.Q (j z) h)
  have e := hyper_square m v (constantMove ℂ (withinMap (j z) h)) (a • H.base z)
    (fun y => rfl) (fun y c => s y c) x
  unfold v at e
  rw [hyper_comp, Map.RΓ_smul, DG.Hom.H_smul] at e
  rw [period, lim, e, ← map_smul]
  rfl

/-- A direction on the fiber is available if one can extend it locally
as a scalar flux. -/
def Available (m : (constant (Y b) ℂ).Hom (w.Q.pull (j b))) : Prop :=
  ∃ W, IsOpen W ∧ range (j b) ⊆ W ∧
    ∀ S ⊆ W, IsOpen S → ∀ h : range (j b) ⊆ S,
      ∃ (v : (w.pull (.subtype S)).Flux) (f : ℂ → ℂ),
        (∀ y c, v.value (withinMap (j b) h y) c = m y c) ∧
        AnalyticAt ℂ f (b:ℂ) ∧
        (∀ᶠ z : U in 𝓝 b, ∀ hz, H.Scalar v.value z hz (f z)) ∧
        H.Scalar v.rate b h (deriv f b)

/-- Available directions span the relative hypercohomology on the fiber. -/
def Generated (b : U) : Prop :=
  ∀ P : (w.Q.pull (j b)).RΓ.H → Prop, P 0 →
    (∀ x y, P x → P y → P (x+y)) →
    (∀ m, H.Available m → ∀ x, P (m.RΓ.H x)) → ∀ x, P x

lemma δ_lim (h : range (j b) ⊆ S) (x) :
    (w.pull (j b)).δ (lim w.Q (j b) h x) =
      lim w.Q (j b) h ((w.pull (.subtype S)).δ x) :=
  natural_jump (w.pull (.subtype S)).ses (w.pull (j b)).ses
    (limitMap w.Q (j b) h) (limitMap A (j b) h) (limitMap w.Q (j b) h)
    (fun _ _ => rfl) (fun _ _ => rfl) x

variable [A.Linear ℂ]

lemma reaches (t : Taut X) (hb : IsEmbedding (j b))
    (flat : H.Flat L) {m : (constant (Y b) ℂ).Hom (w.Q.pull (j b))}
    (av : H.Available m) (x) : (H.test L b).Reaches (m.RΓ.H x) := by
  obtain ⟨W,ow,bw,hw⟩ := av
  obtain ⟨S,sw,o,h,x,rfl⟩ := t.extend_constant hb ow bw x
  obtain ⟨v,f,e,a,hf,d⟩ := hw S sw o h
  refine ⟨S,o,h,v.value.RΓ.H x,?_,?_⟩
  · let c := L b ((H.base b).RΓ.H ((constantMove ℂ (withinMap (j b) h)).RΓ.H x))
    refine ⟨fun z => f z • c, a.smul analyticAt_const, ?_, ?_⟩
    · rw [δ_lim, v.δ_value]
      exact (a.differentiableAt.hasDerivAt.smul_const c).congr_deriv (H.period_scalar L d x).symm
    filter_upwards [flat o h x, hf] with z ez hz h
    exact ((H.period_scalar L (hz h) x).trans (congrArg (f z • ·) (ez h))).symm
  · exact hyper_square v.value (limitMap w.Q (j b) h)
      (constantMove ℂ (withinMap (j b) h)) m (fun _ => rfl)
      (fun y c => e y c) x

lemma good (t : Taut X) (hb : IsEmbedding (j b))
    (flat : H.Flat L) (gen : H.Generated b)
    (o : IsOpen S) (h : range (j b) ⊆ S) (x) :
    H.Good L h x :=
  (H.test L b).holds_of_reaches t hb o h x
    (gen _ (H.test L b).reaches_zero
      (fun _ _ => (H.test L b).reaches_add)
      (fun _ => H.reaches L t hb flat) _)

end Horizon

/-- Global periods and connection satisfy the analytic differential equation. -/
def Flows (w : Wing A) (P : U → w.Q.RΓ.H → V) (b : U) : Prop :=
  ∀ x, ∃ f : ℂ → V, AnalyticAt ℂ f (b:ℂ) ∧
    HasDerivAt f (P b (w.δ x)) (b:ℂ) ∧ (∀ᶠ z : U in 𝓝 b, f z = P z x)

namespace Horizon

variable {w : Wing A} (H : Horizon w j B)
    (L : ∀ z, (B z).RΓ.H →ₗ[ℂ] V) {b : U}

lemma period_pull (z : U) (x) :
    H.period L z ((w.Q.toPull (j z)).RΓ.H x) = L z ((H.ev z).RΓ.H x) := by
  rw [period, ← hyper_comp]
  rfl

theorem flows [A.Linear ℂ] (t : Taut X) (hb : IsEmbedding (j b))
    (flat : H.Flat L) (gen : H.Generated b) :
    Flows w (fun z x => L z ((H.ev z).RΓ.H x)) b := by
  intro x
  obtain ⟨f,a,d,e⟩ := H.good L t hb flat gen isOpen_univ (subset_univ _)
    ((w.Q.toPull _).RΓ.H x)
  rw [lim_pull, Wing.δ_pull, period_pull] at d
  refine ⟨f,a,d,?_⟩
  filter_upwards [e] with z ez
  rw [ez (subset_univ _), lim_pull, period_pull]

end Horizon

lemma Flows.transfer {Z : Type} [TopologicalSpace Z] {C : Sheaf Z}
    [∀ z, Module ℂ (C.stalk z)] {w : Wing A} {w' : Wing C}
    {P : U → w.Q.RΓ.H → V} {P' : U → w'.Q.RΓ.H → V} {b : U}
    (r : Flows w' P' b) {f : CMap Z X} (u : A.Map f C) (h)
    (e : ∀ z x, P' z ((w.map w' u h).RΓ.H x) = P z x) :
    Flows w P b := by
  intro x
  obtain ⟨g,a,d,v⟩ := r ((w.map w' u h).RΓ.H x)
  rw [Wing.δ_map, e] at d
  exact ⟨g,a,d, v.mono (fun z eq => eq.trans (e z x))⟩

end GM
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
