module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Families of points

A subdirect product lemma for gluing points over product rings, fiber
products or completions, isolated here to use with all three.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {S X : Scheme.{0}}
  {R : Type} [CommRing R] {I : Type} {D : I → Type} [∀ i, CommRing (D i)]

def Joint (f : ∀ i, R →+* D i) : Prop :=
  ∀ a b, (∀ i, f i a = f i b) → a = b

lemma Joint.of_one {f : ∀ i, R →+* D i} (i : I) (hi : Function.Injective (f i)) :
    Joint f := fun _ _ e => hi (e i)

variable {f : ∀ i, R →+* D i}

lemma Joint.pt (h : Joint f) (π : X ⟶ S) [IsSeparated π]
    {x y : X.pt R} (base : π.pt x = π.pt y)
    (he : ∀ i, x.map (f i) = y.map (f i)) : x = y := by
  let g : ∐ (fun i => Sp (D i)) ⟶ Sp R := Sigma.desc fun i => Sp.map (f i)
  have inj : Function.Injective g.appTop := by
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
    apply h
    intro i
    change ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (f i)) a =
      ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (f i)) b
    have eq : Sigma.ι _ i ≫ g = Spec.map (CommRingCat.ofHom (f i)) :=
      Sigma.ι_comp_desc ..
    rw [← Scheme.ΓSpecIso_naturality, ← eq, Scheme.Hom.comp_appTop]
    simp only [ConcreteCategory.comp_apply, hab]
  have : IsSchemeTheoreticallyDominant g := by
    constructor
    apply Scheme.IdealSheafData.ext_of_isAffine
    exact bot_unique ((g.ideal_ker_le _).trans_eq
      ((RingHom.injective_iff_ker_eq_bot _).mp inj))
  apply Scheme.pt.ext
  apply ext_of_dense π (congrArg Scheme.pt.hom base) g
  apply Sigma.hom_ext
  intro i
  simp only [g, Sigma.ι_comp_desc_assoc]
  exact congrArg Scheme.pt.hom (he i)

lemma Joint.abs (h : Joint f) [X.IsSeparated] {x y : X.pt R}
    (he : ∀ i, x.map (f i) = y.map (f i)) : x = y :=
  h.pt (terminal.from X) (Scheme.pt.ext (Subsingleton.elim ..)) he

lemma Joint.agp (h : Joint f) {G : AGp S} {s : S.pt R} {x y : G.pt s}
    {t : ∀ i, S.pt (D i)} (c : ∀ i, s.map (f i) = t i)
    (he : ∀ i, G.map _ (c i) x = G.map _ (c i) y) : x = y :=
  AGp.pt.ext (h.pt G.alg.π (x.property.trans y.property.symm)
    fun i => congrArg AGp.pt.val (he i))

lemma agp_injective {D : Type} [CommRing D] {f : R →+* D} (hf : Function.Injective f)
    (G : AGp S) {s : S.pt R} {t : S.pt D} (e : s.map f = t) :
    Function.Injective (G.map f e) :=
  fun _ _ h => (Joint.of_one (f := fun _ => f) () hf).agp (fun _ => e) (fun _ => h)

variable [∀ i, IsLocalRing (D i)]

lemma Joint.glue (h : Joint f) (x : ∀ i, X.pt (D i)) {a : X}
    (hx : ∀ i, (x i).support = a)
    (close : ∀ z, ∃ r, ∀ i, f i r = (x i).eval z) :
    ∃ y : X.pt R, ∀ i, y.map (f i) = x i := by
  classical
  let g i := (x i).evalOs' _ (hx i)
  have lift (u : X.Os a) : ∃ r, ∀ i, f i r = g i u := by
    obtain ⟨r, hr⟩ := close (Function.update 0 a u)
    exact ⟨r, fun i => by rw [hr, Scheme.pt.eval_def' _ _ (hx i),
      Function.update_self]⟩
  choose l hl using lift
  let k : X.Os a →+* R :=
    { toFun := l
      map_zero' := h _ _ fun i => by rw [hl, map_zero, map_zero]
      map_one' := h _ _ fun i => by rw [hl, map_one, map_one]
      map_add' := fun u v => h _ _ fun i => by rw [hl,map_add,map_add,hl,hl]
      map_mul' := fun u v => h _ _ fun i => by rw [hl,map_mul,map_mul,hl,hl] }
  refine ⟨(X.ptOs a).map k, fun i => ?_⟩
  rw [Scheme.pt.map_map, show (f i).comp k = g i from RingHom.ext fun u => hl u i]
  exact Scheme.pt.ptOs_map_evalOs' ..

lemma Joint.glue_agp (h : Joint f) {G : AGp S} [S.IsSeparated]
    {s : S.pt R} {t : ∀ i, S.pt (D i)} (c : ∀ i, s.map (f i) = t i)
    (x : ∀ i, G.pt (t i)) {a : G.alg.X} (hx : ∀ i, (x i).val.support = a)
    (close : ∀ z, ∃ r, ∀ i, f i r = (x i).val.eval z) :
    ∃ y : G.pt s, ∀ i, G.map _ (c i) y = x i := by
  obtain ⟨y, hy⟩ := h.glue (fun i => (x i).val) hx close
  have e : G.alg.π.pt y = s := by
    apply h.abs
    intro i
    rw [← Scheme.pt.pt_map, hy, c, AGp.pt.property]
  exact ⟨⟨y,e⟩, fun i => AGp.pt.ext (hy i)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
