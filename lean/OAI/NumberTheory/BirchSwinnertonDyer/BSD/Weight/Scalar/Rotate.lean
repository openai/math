module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Coincidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Semilinear tricks

* Twist and special Frobenius maps.
* Extend steps through finite targets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {α : R →+* R} {β : S →+* S} {a : R →+* S}

/-- Compare two twists when the base maps commute. -/
def rotate (X : Sch R) (e : a.comp α = β.comp a) :
    (X.bc α).bc a ≅ (X.bc a).bc β :=
  X.bcEq e

private lemma app {b : R →+* S} (e : a = b) (f : S →+* T) (x : (X.bc a).pt f) :
    (X.bcEq e).hom.app f x = X.map (.id _) (congrArg f.comp e) x := by
  subst b
  exact (X.map_id _).symm

lemma rotate_app (e : a.comp α = β.comp a) (f : S →+* T) (x : ((X.bc α).bc a).pt f) :
    (rotate X e).hom.app f x = X.map (.id _) (congrArg f.comp e) x :=
  app e f x

lemma rotate_nat (e : a.comp α = β.comp a) (u : X ⟶ Y) :
    (rotate X e).hom ≫ (u.bc a).bc β = (u.bc α).bc a ≫ (rotate Y e).hom := by
  apply hom_ext
  intro A _ f x
  rw [comp_app,comp_app,rotate_app,rotate_app]
  exact u.naturality ..

lemma rotate_step (e : a.comp α = β.comp a) (s : Step X α) :
    (rotate X e).hom ≫ (s.bc a β e).hom = s.hom.bc a := by
  apply hom_ext
  intro A _ f x
  rw [comp_app,rotate_app]
  exact s.go_map _ _ (.id _) (congrArg f.comp e.symm) x

/-- Twist an R-point to a point of the twist. -/
def spin (α : R →+* R) {X : Sch R} (x : X.pt (.id R)) : (X.bc α).pt (.id R) :=
  X.map α rfl x

lemma spin_nat (u : X ⟶ Y) (x : X.pt (.id R)) :
    (u.bc α).app _ (spin α x) = spin α (u.app _ x) :=
  u.naturality α rfl x

lemma spin_run (s : Step X α) (x : X.pt (.id R)) :
    s.hom.app _ (spin α x) = s.run x :=
  s.via_run x

lemma rotate_spin (e : a.comp α = β.comp a) (x : X.pt (.id R)) :
    (rotate X e).hom.app (.id S) ((X.bc α).map a rfl (spin α x)) =
      spin (X := X.bc a) β (X.map a rfl x) := by
  rw [rotate_app]
  change X.map (.id S) e (X.map a rfl (X.map α rfl x)) = X.map β rfl (X.map a rfl x)
  rw [X.map_map α,map_map,map_map]
  exact X.map_congr e _

variable {f : Fr}

lemma add_pow_Q (a : f.k →+* S) (x y : S) : (x+y)^f.q = x^f.q + y^f.q := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim ..
  · have := expChar_of_injective_ringHom a.injective f.p
    exact map_add (iterateFrobenius S f.p f.n) x y

def powMap (a : f.k →+* S) : S →+* S where
  toFun x := x ^ f.q
  map_add' := add_pow_Q a
  map_zero' := zero_pow f.q_pos.ne'
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _

lemma powMap_comp (a : f.k →+* S) :
    (powMap a).comp a = a.comp f.σk := by
  ext
  rw [RingHom.comp_apply, RingHom.comp_apply,f.σk_apply,map_pow]
  rfl

/-- Relative Frobenius. -/
def relF (Z : Sch f.k) : Z ⟶ Z.bc f.σk where
  app b := Z.map (powMap b) (powMap_comp b)
  naturality {S T} _ _ {a b} i hi x := by
    change Z.map _ _ (Z.map i hi x) = Z.map i (right_whisker _ hi) _
    rw [map_map,map_map]
    exact Z.map_congr (RingHom.ext fun _ => (map_pow i ..).symm) x

lemma relF_nat {Z W : Sch f.k} (u : Z ⟶ W) :
    relF Z ≫ u.bc f.σk = u ≫ relF W :=
  hom_ext fun _ _ => u.naturality ..

lemma relF_spin {Z : Sch f.k} (x : Z.pt (.id f.k)) :
    (relF Z).app _ x = spin f.σk x :=
  Z.map_congr (RingHom.ext fun t => (f.σk_apply t).symm) x

variable {D C : Sch f.R}

def frost (D : Sch f.R) : D.bc f.red ⟶ (D.bc f.σR).bc f.red :=
  relF _ ≫ (rotate _ f.red_σR).inv

lemma frost_rotate :
    frost D ≫ (rotate D f.red_σR).hom = relF _ := by
  rw [frost,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma frost_nat (d : D ⟶ C) :
    frost D ≫ (d.bc f.σR).bc f.red = d.bc f.red ≫ frost C := by
  rw [← cancel_mono (rotate C f.red_σR).hom, Category.assoc, ← rotate_nat,
    ← Category.assoc, frost_rotate, Category.assoc, frost_rotate, relF_nat]

private lemma inj (e : X ≅ Y) (a : R →+* S) : Function.Injective (e.hom.app a) :=
  (isoPt e a).injective

lemma frost_spin (x : D.pt (.id _)) :
    (frost D).app (.id _) (D.map f.red rfl x) =
      (D.bc f.σR).map f.red rfl (spin f.σR x) := by
  apply inj (rotate D f.red_σR) (.id _)
  rw [rotate_spin,← comp_app,frost_rotate,relF_spin]

variable (s : Step C f.σR)

def iceMap : C.bc f.red ⟶ C.bc f.red :=
  frost C ≫ s.hom.bc f.red

lemma ice_eq :
    iceMap s = relF _ ≫ (s.bc _ _ f.red_σR).hom := by
  rw [iceMap,← rotate_step f.red_σR,← Category.assoc,frost_rotate]

lemma frost_d (d : D ⟶ C) :
    frost D ≫ (d.bc f.σR ≫ s.hom).bc f.red =
      d.bc f.red ≫ iceMap s := by
  rw [iceMap,← Category.assoc,← frost_nat,Category.assoc]
  rfl

lemma ice_run (x : C.pt f.red) :
    (iceMap s).app (.id _) x = (s.bc _ _ f.red_σR).run x := by
  rw [ice_eq,comp_app,relF_spin,spin_run]

lemma ice_map (x : C.pt (.id _)) :
    (iceMap s).app (.id _) (C.map f.red rfl x) = C.map f.red rfl (s.run x) := by
  rw [ice_run,s.run_bc_map]

private lemma map_eq_map {a : R →+* S} (i : S →+* T)
    {b : R →+* T} (e : i.comp a = b) (y z : X.pt a) :
    X.map i e y = X.map i e z ↔ X.map i rfl y = X.map i rfl z := by
  subst b; rfl

lemma ice_coincidence : Coincidence (iceMap s) f.q where
  gt := f.one_lt_q
  eqn {S} _ {a} y z := by
    rw [ice_eq,comp_app,comp_app]
    exact ⟨powMap a,fun _ => rfl,((inj (s.bc _ _ f.red_σR).iso a).eq_iff).trans
      (map_eq_map _ (powMap_comp a) y z)⟩

lemma approximation (f : Fr) : DVRApprox f.R := by
  intro s hs
  obtain ⟨D,h,v⟩ := f.DVR s hs
  exact ⟨D,h,inferInstance,v⟩

lemma iso_connected (e : X ≅ Y) (h : ConnectedSpace Y.scheme.left) :
    ConnectedSpace X.scheme.left := by
  have := (isIso_scheme_iff e.hom).mpr inferInstance
  exact e.hom.scheme.left.homeomorph.connectedSpace_iff.mpr h

lemma connected_bc (ha : Function.Bijective a) (h : ConnectedSpace X.scheme.left) :
    ConnectedSpace (X.bc a).scheme.left := by
  have : IsIso (CommRingCat.ofHom a) := (ConcreteCategory.isIso_iff_bijective _).mpr ha
  have : IsIso (spMap a) := by unfold spMap; infer_instance
  have := (X.isPullback_bc a).isIso_fst_of_isIso
  exact (X.bcProj a).homeomorph.connectedSpace_iff.mpr h

lemma twist_connected (h : ConnectedSpace (D.bc f.gen).scheme.left) :
    ConnectedSpace ((D.bc f.σR).bc f.gen).scheme.left :=
  iso_connected (rotate D f.gen_σR) (connected_bc f.bijective_σ h)

lemma twisted_finite (d : D ⟶ C) [IsFinite d.scheme.left] :
    IsFinite (d.bc f.σR ≫ s.hom).scheme.left := by
  have := prop_bc @IsFinite d inferInstance f.σR
  have : IsIso s.hom.scheme.left := (isIso_scheme_iff s.iso.hom).mpr inferInstance
  rw [scheme_comp,Over.comp_left]
  infer_instance

lemma extend_generic_step [Smooth D.scheme.hom]
    (conn : ConnectedSpace (D.bc f.gen).scheme.left)
    (d : D ⟶ C) [IsFinite d.scheme.left]
    (t : Step (D.bc f.gen) f.σ)
    (h : t.Over (s.bc _ _ f.gen_σR) (d.bc f.gen)) :
    ∃ v : Step D f.σR, v.Over s d ∧ v.bc _ _ f.gen_σR = t := by
  have := twisted_finite s d
  have := MorphismProperty.of_isPullback (D.isPullback_bc f.σR) (P := @Smooth) inferInstance
  obtain ⟨e,p,u⟩ := finite_iso (approximation f) (twist_connected conn) conn
    (d.bc f.σR ≫ s.hom) d (rotate D f.gen_σR ≪≫ t.iso) (by
      change (_ ≫ t.hom) ≫ _ = (d.bc _).bc _ ≫ s.hom.bc _
      rw [Category.assoc,h.comm, ← Category.assoc, rotate_nat, Category.assoc, rotate_step])
  refine ⟨Step.ofIso e, Step.square_iff.mpr ?_, Step.ext ?_⟩
  · rw [Step.hom_ofIso,p]
  · rw [← cancel_epi (rotate D f.gen_σR).hom, rotate_step, Step.hom_ofIso, u]
    rfl

lemma extend_open_step {U : Sch f.R} [Smooth D.scheme.hom] [Smooth U.scheme.hom]
    (conn : ConnectedSpace (D.bc f.gen).scheme.left)
    (c : ConnectedSpace (U.bc f.gen).scheme.left)
    (d : D ⟶ C) [IsFinite d.scheme.left]
    (j : U ⟶ D) [IsOpenImmersion j.scheme.left]
    (t : Step U f.σR) (h : t.Over s (j ≫ d)) :
    ∃ v : Step D f.σR, v.Over s d ∧ t.Over v j := by
  let d' := d.bc f.σR ≫ s.hom
  let j' := j.bc f.σR
  have : IsFinite d'.scheme.left := twisted_finite s d
  have : IsOpenImmersion j'.scheme.left := prop_bc @IsOpenImmersion _ inferInstance _
  have := MorphismProperty.of_isPullback (D.isPullback_bc f.σR) (P := @Smooth) inferInstance
  have := MorphismProperty.of_isPullback (U.isPullback_bc f.σR) (P := @Smooth) inferInstance
  have := integral_model _ _ conn
  have := integral_model _ _ c
  have := integral_model _ _ (twist_connected conn)
  have := integral_model _ _ (twist_connected c)
  have e : t.iso.hom ≫ j ≫ d = j' ≫ d' := h.comm
  obtain ⟨v,p,q⟩ := finite_open j' ((approximation f).normal _) d' d
    (t.iso.hom ≫ j) (by rw [Category.assoc,e])
  obtain ⟨w,r,u⟩ := finite_open j ((approximation f).normal _) d d'
    (t.iso.inv ≫ j') (by rw [Category.assoc, ← e,Iso.inv_hom_id_assoc])
  have vw : v ≫ w = 𝟙 _ := ext_open j' d'
    (by rw [Category.assoc,r,p,Category.id_comp])
    (by rw [← Category.assoc,q,Category.assoc,u,Iso.hom_inv_id_assoc,Category.comp_id])
  have wv : w ≫ v = 𝟙 _ := ext_open j d
    (by rw [Category.assoc,p,r,Category.id_comp])
    (by rw [← Category.assoc,u,Category.assoc,q,Iso.inv_hom_id_assoc,Category.comp_id])
  refine ⟨Step.ofIso ⟨v,w,vw,wv⟩, Step.square_iff.mpr ?_, Step.square_iff.mpr ?_⟩
  · rw [Step.hom_ofIso]; exact p
  · rw [Step.hom_ofIso]; exact q.symm

lemma spin_bijective (h : Function.Bijective α) : Function.Bijective (spin (X := X) α) :=
  Step.map_bijective X rfl h

lemma run_range (h : Function.Bijective α) {t : Step X α} {s : Step Y α}
    {u : X ⟶ Y} (e : t.Over s u) (y : Y.pt (.id _)) :
    s.run y ∈ Set.range (u.app _) ↔ y ∈ Set.range (u.app _) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := (t.run_bijective h).2 x
    exact ⟨x,(s.run_bijective h).1 ((e.run x).symm.trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,e.run x⟩

section AC

variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k} {X Y Z : Sch k}
variable [Smooth X.scheme.hom]

lemma closed_iso [Smooth Y.scheme.hom] (u : X ⟶ Z) (v : Y ⟶ Z)
    [IsClosedImmersion u.scheme.left] [IsClosedImmersion v.scheme.left]
    (h : Set.range (u.app (.id k)) = Set.range (v.app (.id k))) :
    ∃ e : X ≅ Y, e.hom ≫ v = u := by
  have := SmoothIntegral.reduced X.scheme.hom
  have := SmoothIntegral.reduced Y.scheme.hom
  obtain ⟨a,p⟩ := lift_closed_ac v u (fun x => h.le ⟨x,rfl⟩)
  obtain ⟨b,q⟩ := lift_closed_ac u v (fun x => h.ge ⟨x,rfl⟩)
  have := (mono_scheme_iff u).mp inferInstance
  have := (mono_scheme_iff v).mp inferInstance
  refine ⟨⟨a,b,?_,?_⟩,p⟩
  · rw [← cancel_mono u,Category.assoc,q,p,Category.id_comp]
  · rw [← cancel_mono v,Category.assoc,p,q,Category.id_comp]

lemma closed_step (hσ : Function.Bijective σ)
    (i : X ⟶ Y) [IsClosedImmersion i.scheme.left] (s : Step Y σ)
    (h : ∀ y, s.run y ∈ Set.range (i.app _) ↔ y ∈ Set.range (i.app _)) :
    ∃ t : Step X σ, t.Over s i := by
  let u := i.bc σ ≫ s.hom
  have := MorphismProperty.of_isPullback (X.isPullback_bc σ) (P := @Smooth) inferInstance
  have : IsClosedImmersion u.scheme.left := by
    have := prop_bc @IsClosedImmersion i inferInstance σ
    have : IsIso s.hom.scheme.left := (isIso_scheme_iff s.iso.hom).mpr inferInstance
    unfold u
    rw [scheme_comp,Over.comp_left]
    infer_instance
  have e (x : X.pt (.id k)) : u.app _ (spin σ x) = s.run (i.app _ x) := by
    rw [comp_app,spin_nat,spin_run]
  obtain ⟨d,q⟩ := closed_iso u i (by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := (spin_bijective hσ).2 x
      exact e x ▸ (h _).mpr ⟨x,rfl⟩
    · intro y hy
      obtain ⟨y,rfl⟩ := (s.run_bijective hσ).2 y
      obtain ⟨x,rfl⟩ := (h _).mp hy
      exact ⟨_,e x⟩)
  exact ⟨Step.ofIso d,Step.square_iff.mpr (by rw [Step.hom_ofIso]; exact q)⟩

lemma iso_step (hσ : Function.Bijective σ) (i : X ⟶ Y) [IsIso i] (s : Step Y σ) :
    ∃ t : Step X σ, t.Over s i := by
  have := (isIso_scheme_iff i).mpr inferInstance
  apply closed_step hσ
  intro y
  rw [((isIso_iff_app i).mp inferInstance _).2.range_eq]
  simp

end AC

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
