module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.TBundle
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.IdealLin

/-! # Dual of an ideal, and tangent evaluation -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [IsLocalRing R]
  [CommRing S] [IsLocalRing S]

namespace D

variable {I : X.IdealSheafData}

abbrev Fiber (I : X.IdealSheafData) (x : X.pt R) :=
  I.stalk x.support →ₛₗ[x.evalOs] R

lemma genStalk (I : X.IdealSheafData) {x y : X} (h : y ⤳ x) :
    (I.stalk x).map (X.generizationOs h) = I.stalk y := by
  rw [← I.eval_ptOs, ← I.eval_ptOs y, ← I.eval_map, ptOs_map_generizationOs]

def raw (a : X.Raw) {x : X.pt R} (h : a x.support ∈ I.stalk x.support) :
    Fiber I x →ₗ[R] R where
  toFun v := v ⟨_, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ext_gen {x : X} {y : X.pt R} (g : y.support ⤳ x) {v w : Fiber I y}
    (h : ∀ a : X.Raw, X.RegAt x a → ∀ (_hx : a x ∈ I.stalk x)
      (hy : a y.support ∈ I.stalk y.support),
      raw a hy v = raw a hy w) : v = w := by
  apply ideal_lin_ext (genStalk I g)
  rintro ⟨m, hm⟩ him
  obtain ⟨b, hb, e⟩ := him
  obtain ⟨a, ha, he⟩ := X.exists_regAt b
  have : a y.support = m := by rw [← ha.generizationOs g, he]; exact e
  subst m
  exact h a ha (he.symm ▸ hb) hm

lemma mem_gen {x y : X} {a : X.Raw} (g : y ⤳ x) (ha : X.RegAt x a)
    (hx : a x ∈ I.stalk x) : a y ∈ I.stalk y := by
  rw [← ha.generizationOs g, ← genStalk I g]
  exact Ideal.mem_map_of_mem _ hx

variable {x : X.pt R} {y : X.pt S}

lemma exists_map (φ : R →+* S) (e : x.map φ = y) (v : Fiber I x) :
    ∃ w : Fiber I y, ∀ a : X.Raw, X.RegAt x.support a →
      ∀ (hx : a x.support ∈ I.stalk x.support) (hy : a y.support ∈ I.stalk y.support),
        raw a hy w = φ (raw a hx v) := by
  have g : y.support ⤳ x.support := e ▸ x.specializes_support_map φ
  let u : I.stalk x.support →ₛₗ[y.evalOs.comp (X.generizationOs g)] S :=
    { toFun := fun b => φ (v b)
      map_add' := by simp
      map_smul' := by intros; rw [pt.evalOs_comp_gen φ e]; simp }
  obtain ⟨w,h⟩ := ideal_extend _ _ _ (genLoc X g) (genStalk I g) y.evalOs u
  exact ⟨w, fun a ha hx hy => (congrArg w (Subtype.ext (ha.generizationOs g).symm)).trans
    (h ⟨_,hx⟩)⟩

def map (φ : R →+* S) (e : x.map φ = y) : Fiber I x →ₛₗ[φ] Fiber I y where
  toFun v := (exists_map φ e v).choose
  map_add' v w := ext_gen (e ▸ x.specializes_support_map φ) (fun a ha hx hy => by
    rw [map_add, (exists_map φ e v).choose_spec a ha hx hy,
      (exists_map φ e w).choose_spec a ha hx hy,
      (exists_map φ e (v+w)).choose_spec a ha hx hy, map_add, map_add])
  map_smul' r v := ext_gen (e ▸ x.specializes_support_map φ) (fun a ha hx hy => by
    rw [map_smul, (exists_map φ e v).choose_spec a ha hx hy,
      (exists_map φ e (r • v)).choose_spec a ha hx hy]
    simp)

lemma raw_map (φ : R →+* S) (e : x.map φ = y) (v : Fiber I x) (a : X.Raw)
    (ha : X.RegAt x.support a) (hx : a x.support ∈ I.stalk x.support)
    (hy : a y.support ∈ I.stalk y.support) :
    raw a hy (map φ e v) = φ (raw a hx v) :=
  (exists_map φ e v).choose_spec a ha hx hy

end D

open D

def D (I : X.IdealSheafData) : Bundle X where
  fiber := Fiber I
  acg _ := inferInstance
  mod _ := inferInstance
  map := map
  map_id v := ext_gen (specializes_refl _) (fun a ha hx hy =>
    raw_map _ _ v a ha hx hy)
  map_map := by
    intro _ _ _ _ _ _ _ _ _ x y z φ e ψ d v
    have g : y.support ⤳ x.support := e ▸ x.specializes_support_map φ
    have h : z.support ⤳ y.support := d ▸ y.specializes_support_map ψ
    apply ext_gen (h.trans g)
    intro a ha hx hz
    have hy := mem_gen g ha hx
    rw [raw_map ψ d _ a ((ha.eventually.filter_mono g).self_of_nhds) hy hz,
      raw_map φ e v a ha hx hy, raw_map _ _ v a ha hx hz]
    rfl

namespace D

variable {I : X.IdealSheafData} {J : Y.IdealSheafData}

lemma ext {x : X.pt R} {v w : Fiber I x}
    (h : ∀ a : X.Raw, X.RegAt x.support a →
      ∀ (hx : a x.support ∈ I.stalk x.support), raw a hx v = raw a hx w) : v = w :=
  ext_gen (specializes_refl _) (fun a ha hx _ => h a ha hx)

variable (f : X ⟶ Y) (le : J.comap f ≤ I)

include le in
lemma mem_push (x : X) (a : Y.Raw) (ha : a (f x) ∈ J.stalk (f x)) :
    f.rawMap a x ∈ I.stalk x :=
  (J.comap_le_iff_stalk f I).mp le x (Ideal.mem_map_of_mem _ ha)

def pre (x : X) : J.stalk (f x) →ₛₗ[f.mapOs x] I.stalk x where
  toFun a := ⟨f.mapOs x a,
    (J.comap_le_iff_stalk f I).mp le x (Ideal.mem_map_of_mem _ a.2)⟩
  map_add' a b := Subtype.ext (map_add (f.mapOs x) (a : Y.Os _) b)
  map_smul' r a := Subtype.ext (map_mul (f.mapOs x) r a)

def compSL {A B : Type} [CommRing A] [CommRing B]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    {φ : A →+* B} (k : M →ₛₗ[φ] N) {ψ : B →+* R} {χ : A →+* R}
    (g : χ = ψ.comp φ) : (N →ₛₗ[ψ] R) →ₗ[R] (M →ₛₗ[χ] R) where
  toFun v := {
    toFun := fun a => v (k a)
    map_add' := by simp
    map_smul' := by intros; rw [k.map_smulₛₗ, v.map_smulₛₗ, g]; rfl
  }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

def push {x : X.pt R} {y : Y.pt R} (e : f.pt x = y) :
    Fiber I x →ₗ[R] Fiber J y := by
  subst y
  exact compSL (pre f le x.support)
    (ψ := x.evalOs) (χ := (f.pt x).evalOs) (pt.evalOs_pt f x)

lemma raw_push {x : X.pt R} {y : Y.pt R} (e : f.pt x = y) (v : Fiber I x) (a : Y.Raw)
    (hy : a y.support ∈ J.stalk y.support)
    (hx : f.rawMap a x.support ∈ I.stalk x.support) :
    raw a hy (push f le e v) = raw (f.rawMap a) hx v := by
  subst y; rfl

lemma pushMap {x : X.pt R} {x' : X.pt S} {y : Y.pt R} {y' : Y.pt S}
    (e : f.pt x = y) (e' : f.pt x' = y') (φ : R →+* S)
    (h : x.map φ = x') (g : y.map φ = y') (v : Fiber I x) :
    push f le e' (map φ h v) = map φ g (push f le e v) := by
  apply ext_gen (g ▸ y.specializes_support_map φ)
  intro a ra hy hy'
  rw [raw_map φ g _ a ra hy hy']
  subst y y'
  change raw (f.rawMap a) (mem_push f le _ a hy') _ = _
  exact raw_map φ h _ _ (RegAt.map f _ ra) (mem_push f le _ a hy)
    (mem_push f le _ a hy')

lemma kill {x : X.pt R} (hx : I.eval x = ⊥) (a : I.stalk x.support) :
    x.evalOs a = 0 := by
  change _ ∈ (⊥ : Ideal R)
  rw [← hx, I.eval_eq]
  exact Ideal.mem_map_of_mem _ a.2

def tan {x : X.pt R} (hx : I.eval x = ⊥) : f.Tangent x →ₗ[R] Fiber I x where
  toFun v := {
    toFun := fun a => v a
    map_add' := fun a b => map_add v _ _
    map_smul' := fun r a => by
      change v (r * a) = _
      rw [v.leibniz, kill hx, zero_mul, add_zero]; rfl
  }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

lemma raw_tan {x : X.pt R} (hx : I.eval x = ⊥) (v : f.Tangent x) (a : X.Raw)
    (ha : a x.support ∈ I.stalk x.support) :
    raw a ha (tan f hx v) = v.raw a := rfl

lemma tanMap {x : X.pt R} {y : X.pt S} (hx : I.eval x = ⊥) (hy : I.eval y = ⊥)
    (φ : R →+* S) (e : x.map φ = y) (v : f.Tangent x) :
    tan f hy (f.tangentMap φ e v) = map φ e (tan f hx v) :=
  ext_gen (e ▸ x.specializes_support_map φ) (fun a ra mx my => by
    rw [raw_map φ e _ a ra mx my, raw_tan, raw_tan,
      Hom.tangentMap_raw_of_reg φ e v a ra])

end D

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
