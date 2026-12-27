module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ctx.Planks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue

/-! Čech equalizer on a pair of affine opens with affine overlap. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Sch

variable {R S : Type} [CommRing R] [CommRing S] {X : Sch R}
variable {C : Ctx X} {w : C.Code}

structure Gate (X : Sch R) where
  arm : Bool → X.OpenSub
  heart : X.OpenSub
  meet : heart = arm false ⊓ arm true
  cov : BinaryCover (arm false).ι (arm true).ι
  arm_aff i : (arm i).obj.Aff
  heart_aff : heart.obj.Aff

namespace Gate

attribute [instance] Gate.arm_aff Gate.heart_aff

variable (G : Gate X)

def bc (f : R →+* S) : Gate (X.bc f) where
  arm i := (G.arm i).bc f
  heart := G.heart.bc f
  meet := OpenSub.ext fun {_} _ {g} x => by
    rw [G.meet, OpenSub.contains_inf]
    exact OpenSub.contains_inf (a := g.comp f) _ _ x
  cov := G.cov.bc f
  arm_aff i := inferInstanceAs ((G.arm i).obj.bc f).Aff
  heart_aff := inferInstanceAs (G.heart.obj.bc f).Aff

lemma le (i : Bool) : G.heart ≤ G.arm i := by rw [G.meet]; cases i <;> simp

abbrev link (i : Bool) := OpenSub.inclusion (G.le i)

lemma pushout : IsPushout (G.link false) (G.link true) (G.arm false).ι (G.arm true).ι := by
  apply G.cov.pushout
  rcases G with ⟨U,_,rfl,_,_,_⟩
  exact (OpenSub.inf_square (U false) (U true)).pb

lemma cover {K : Type} [CommRing K] [IsLocalRing K] {f : R →+* K} (x : X.pt f) :
    ∃ i, (G.arm i).contains x := by
  obtain ⟨L,_,a,y,e⟩ := Sch.exists_support_field (X.support x)
  simp_rw [OpenSub.contains_local, ← e, ← OpenSub.contains_local]
  rcases G.cov.cov y with ⟨z,ez⟩ | ⟨z,ez⟩
  · exact ⟨false, ez ▸ z.2⟩
  · exact ⟨true, ez ▸ z.2⟩

abbrev tip (w : C.Code) (i : Bool) := Code.pull (G.arm i).ι w
abbrev hub (w : C.Code) := Code.pull G.heart.ι w

def edge (i : Bool) :
    (C.pull (G.arm i).ι).Palette →ₐ[R] (C.pull G.heart.ι).Palette :=
  rinse _ (G.link i)

lemma tone_edge (i : Bool) {x : (C.pull (G.arm i).ι).Palette} (h : Tone (G.tip w i) x) :
    Tone (G.hub w) (G.edge i x) :=
  h.rinse (G.link i)

@[simp] lemma edge_rinse (i : Bool) (x : C.Palette) :
    G.edge i (C.rinse (G.arm i).ι x) = C.rinse G.heart.ι x := rfl

lemma joint {x y : C.Palette}
    (h : ∀ i, C.rinse (G.arm i).ι x = C.rinse (G.arm i).ι y) : x = y := by
  ext p s
  apply Module.eq_of_localization_maximal _ (fun I _ => Algebra.linearMap p (Localization.AtPrime I))
  intro I _
  let q := p.under (.of (algebraMap p (Localization.AtPrime I)))
  let j : p ⟶ q := p.to _
  change j.φ (Ctx.read s x) = j.φ (Ctx.read s y)
  rw [x.natural,y.natural]
  have : IsLocalRing q := inferInstanceAs (IsLocalRing (Localization.AtPrime I))
  obtain ⟨i,e⟩ := G.cover q.x
  let z : (G.arm i).obj.Arg := .of ⟨q.x,e⟩
  exact congrArg (read (p := z) (C := C.pull _) (C.map j s)) (h i)

lemma section_glue (L : LineBundle X)
    (s : (L.pull (G.arm false).ι).Section) (t : (L.pull (G.arm true).ι).Section)
    (h : s.pull (G.link false) = t.pull (G.link true)) :
    ∃ u : L.Section, u.pull (G.arm false).ι = s ∧ u.pull (G.arm true).ι = t := by
  obtain ⟨d,e,f⟩ := G.pushout.exists_desc (L.vectorLift _ s) (L.vectorLift _ t)
    (congrArg (L.vectorLift G.heart.ι) h)
  obtain ⟨u,rfl⟩ := L.exists_vectorLift (show d ≫ L.vectorProj = 𝟙 X from G.pushout.hom_ext
    (by rw [← Category.assoc,e]; rfl)
    (by rw [← Category.assoc,f]; rfl))
  exact ⟨u,L.vectorLift_injective _ e,L.vectorLift_injective _ f⟩

lemma glue {x : (C.pull (G.arm false).ι).Palette} {y : (C.pull (G.arm true).ι).Palette}
    (hx : Tone (G.tip w false) x) (hy : Tone (G.tip w true) y)
    (e : G.edge false x = G.edge true y) :
    ∃ z, Tone w z ∧ C.rinse (G.arm false).ι z = x ∧ C.rinse (G.arm true).ι z = y := by
  obtain ⟨L,r,rfl⟩ := w.effective
  obtain ⟨s,rfl⟩ := (r.pull _).ink_surj hx
  obtain ⟨t,rfl⟩ := (r.pull _).ink_surj hy
  obtain ⟨u,rfl,rfl⟩ := G.section_glue L s t ((r.pull G.heart.ι).ink_injective e)
  exact ⟨_,r.tone u,rfl,rfl⟩

abbrev Duo (w : C.Code) := (wt (G.tip w false)) × (wt (G.tip w true))

def residue (w : C.Code) (i : Bool) : wt (G.tip w i) →ₗ[R] wt (G.hub w) :=
  sendWt _ (G.link i)

@[simp] lemma residue_val (i : Bool) (x : wt (G.tip w i)) :
    (G.residue w i x).val = G.edge i x := rfl

def cut (w : C.Code) : wt w →ₗ[R] G.Duo w := (sendWt _ _).prod (sendWt _ _)

def delta (w : C.Code) : G.Duo w →ₗ[R] wt (G.hub w) :=
  diff (G.residue w false) (G.residue w true)

lemma delta_val (x : G.Duo w) :
    (G.delta w x).val = G.edge false x.1 - G.edge true x.2 := by
  rw [delta,diff_apply]
  rfl

lemma injective (w : C.Code) : Function.Injective (G.cut w) := by
  intro x y h
  refine Subtype.ext (G.joint ?_)
  rintro (_ | _)
  · exact congrArg (fun z => z.1.1) h
  · exact congrArg (fun z => z.2.1) h

lemma full (w : C.Code) : Function.Exact (G.cut w) (G.delta w) := by
  intro x
  rw [Subtype.ext_iff, delta_val, ZeroMemClass.coe_zero, sub_eq_zero]
  constructor
  · intro e
    obtain ⟨z,hz,a,b⟩ := G.glue (tone_of x.1) (tone_of x.2) e
    exact ⟨⟨z,hz⟩,Prod.ext (Subtype.ext a) (Subtype.ext b)⟩
  · rintro ⟨x,rfl⟩
    rfl

/-- Acyclic at positive Čech degree. -/
def Acyclic (w : C.Code) : Prop := Function.Surjective (G.delta w)

lemma split (ac : G.Acyclic w) {x} (hx : Tone (G.hub w) x) :
    ∃ y z, Tone (G.tip w false) y ∧ Tone (G.tip w true) z ∧
      G.edge false y - G.edge true z = x := by
  obtain ⟨v,e⟩ := ac ⟨x,hx⟩
  exact ⟨_,_,tone_of v.1,tone_of v.2,by rw [← delta_val,e]⟩

open Function

lemma through [Algebra R S] (w : C.Code)
    (i : Injective ((G.cut w).baseChange S))
    (e : Exact ((G.cut w).baseChange S) ((G.delta w).baseChange S)) :
    Transfer (liftWt w (algebraMap R S)) := by
  let f := algebraMap R S
  let K := G.bc f
  let v := Code.bc f w
  refine Transfer.kernel
    ((transfer_aff (S := S) (G.tip w false)).twin (transfer_aff (G.tip w true)))
    (transfer_aff (G.hub w))
    (G.cut w) (G.delta w) (K.cut v) (K.delta v)
    (fun _ => rfl) ?_ (K.injective v) (K.full v) i e
  intro x
  apply Subtype.ext
  -- The target chart rings identify strictly.
  rw [liftWt_val, delta_val, map_sub]
  symm; exact K.delta_val (w := v) _

include G in
lemma flat [Algebra R S] [Module.Flat R S] (w : C.Code) :
    Transfer (liftWt w (algebraMap R S)) :=
  G.through w (Module.Flat.lTensor_preserves_injective_linearMap _ (G.injective w))
    (Module.Flat.lTensor_exact S (G.full w))

lemma field_base {k : Type} [Field k] [Algebra R k] (w : C.Code)
    {ι : Type*} [Fintype ι] {r : ι → R} (hr : Ideal.span (Set.range r) = RingHom.ker (algebraMap R k))
    (a : G.Acyclic w) (b : Lifts r (G.delta w)) :
    Transfer (liftWt w (algebraMap R k)) :=
  G.through w (b.field_inj r _ _ (G.injective w) (G.full w) hr)
    (lTensor_exact k (G.full w) a)

lemma joint_func {x y : X.Func}
    (h : ∀ i, (G.arm i).ι.pullFun x = (G.arm i).ι.pullFun y) : x = y :=
  (unit X).oil_injective (G.joint fun i => by rw [rinse_oil,rinse_oil,h])

lemma edge_oil (i : Bool) (x : (G.arm i).obj.Func) :
    G.edge i ((C.pull (G.arm i).ι).oil x) =
      (C.pull G.heart.ι).oil ((G.link i).pullFun x) :=
  rinse_oil (G.link i) x

lemma glue_func (x : (G.arm false).obj.Func) (y : (G.arm true).obj.Func)
    (h : (G.link false).pullFun x = (G.link true).pullFun y) :
    ∃ z, (G.arm false).ι.pullFun z = x ∧ (G.arm true).ι.pullFun z = y := by
  obtain ⟨z,hz,i,j⟩ := G.glue (C := unit X) (w := 1)
    (Tone.oil _ x) (Tone.oil _ y) (by rw [edge_oil,edge_oil,h])
  obtain ⟨z,rfl⟩ := hz.of_one
  rw [rinse_oil] at i j
  exact ⟨z, oil_injective _ i, oil_injective _ j⟩

include G in
lemma flat_func [Algebra R S] [Module.Flat R S] :
    Transfer (liftFunc X (algebraMap R S)) :=
  (G.flat (C := unit X) 1).transport (unit X).oilEquiv ((unit X).bc _).oilEquiv
    (fun _ => Subtype.ext (steep_oil _ _))

end Gate

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
