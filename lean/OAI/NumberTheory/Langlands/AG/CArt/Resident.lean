module

public import OAI.NumberTheory.Langlands.AG.CArt.Cut

/-!
# The resident diagram
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

section

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {σ : R →+* S} {τ : S →+* T} {ρ : T →+* U} {μ : R →+* T} {ν : S →+* U}
variable {D : BComplex R} {E : BComplex S} {F : BComplex T} {H : BComplex U}

lemma Cmp.pre2 {i : BComplex.Map ν E H} {b : BComplex.Map τ E F}
    {c : BComplex.Map ρ F H} (e : c.comp b ≈ₘ i) (a : BComplex.Map σ D E) :
    c.comp (b.comp a) ≈ₘ i.comp a := e.pre a

lemma Cmp.post2 {i : BComplex.Map μ D F} {a : BComplex.Map σ D E}
    {b : BComplex.Map τ E F} (e : b.comp a ≈ₘ i) (c : BComplex.Map ρ F H) :
    (c.comp b).comp a ≈ₘ c.comp i := e.post c

variable {V : Type} [CommRing V] {τ' : S →+* V} {ρ' : V →+* U} {J : BComplex V}

lemma Cmp.pre_sq {b : BComplex.Map τ E F} {c : BComplex.Map ρ F H}
    {b' : BComplex.Map τ' E J} {c' : BComplex.Map ρ' J H}
    (e : c.comp b ≈ₘ c'.comp b') (a : BComplex.Map σ D E) :
    c.comp (b.comp a) ≈ₘ c'.comp (b'.comp a) := e.pre a

lemma cmp_assoc (c : BComplex.Map ρ F H) (b : BComplex.Map τ E F)
    (a : BComplex.Map σ D E) : (c.comp b).comp a ≈ₘ c.comp (b.comp a) := .refl _

lemma leave_resMap (e : ∀ x, ν (σ x) = ρ (μ x)) (f : BComplex.Map ν E H) :
    (leave ρ H).comp (resMap e f) ≈ₘ f.comp (leave σ E) :=
  cmp_ext (fun _ => (e _).symm) (fun _ => rfl)

end

lemma cart_resMap {R S T U : CommRingCat.{0}} {σ : R ⟶ S} {τ : R ⟶ T}
    {ν : S ⟶ U} {ρ : T ⟶ U} (sq : IsPushout σ τ ν ρ)
    {e : ∀ x, ν.hom (σ.hom x) = ρ.hom (τ.hom x)}
    {D : BComplex S} {E : BComplex U} {f : BComplex.Map ν.hom D E}
    (h : f.IsCart) : (resMap e f).IsCart := by
  obtain ⟨F, g, i, a, b, c⟩ := h
  refine ⟨_, resMap e g, resHom ρ.hom i, IsBC.res sq a, resEqv _ b, ?_⟩
  refine leave_cancel ?_
  change (leave _ _).comp (resMap e (i.comp g)) ≈ₘ _
  exact (leave_resMap ..).trans (((Cmp.intro c).pre _).trans (leave_resMap ..).symm)

def resident (P : CD s.cutGD.mesh) : CD G.mesh where
  obj x := restrict (ring (q s x)) (P.obj (pt s x))
  map a := resMap (comm s a) (P.map (forward s a).step)
  comp {A B C φ ψ x y z} a b := by
    refine leave_cancel (((leave_resMap (comm s b) _).pre_sq _).trans ?_)
    exact ((leave_resMap (comm s a) _).post _).trans
      (((forward_comp P a b).pre2 _).trans
        (leave_resMap (comm s (G.mesh.comp a b)) _).symm)

def sail (P : CD s.cutGD.mesh) (x : X A) :
    BComplex.Map (ring (q s x)) ((resident P).obj x) (P.obj (pt s x)) :=
  leave (ring (q s x)) _

lemma sail_nat (P : CD s.cutGD.mesh) (a : G.Step φ x y) :
    (sail P y).comp ((resident P).map a) ≈ₘ (P.map (forward s a).step).comp (sail P x) :=
  leave_resMap (comm s a) _

lemma sail_cancel (P : CD s.cutGD.mesh) {D : BComplex B} {σ : B →+* A}
    {f g : BComplex.Map σ D ((resident P).obj x)}
    (e : (sail P x).comp f ≈ₘ (sail P x).comp g) : f ≈ₕ g :=
  leave_cancel e

lemma sail_qi (P : CD s.cutGD.mesh) (x : X A) : (sail P x).QI := leave_qi _ _

variable {P P' P'' : CD s.cutGD.mesh}

lemma resident_cart (h : P.Cart) : (resident P).Cart :=
  fun _ _ _ _ _ a => cart_resMap (forward_sq s a) (e := comm s a) (h _)

def rHom (f : P ⟶ P') : resident P ⟶ resident P' where
  app x := resHom (ring (q s x)) (f.app (pt s x))
  nat {A B φ x y} a := by
    obtain ⟨h, u, v⟩ := f.nat (forward s a).step
    exact ⟨⟨⟨h, map_add h⟩, fun c z =>
      (map_smulₛₗ h (ring (q s x) c) z).trans (congrArg (· • (h z)) (comm s a c))⟩, u, v⟩

lemma resident_triangle (t : CD.Triangle P P' P'') :
    CD.Triangle (resident P) (resident P') (resident P'') := by
  obtain ⟨f, g, h, t⟩ := t
  exact ⟨rHom f, rHom g, rHom h, fun _ x => triangle_res (t (pt s x)) _⟩

end CArt
end OAI.NumberTheory.Langlands.AG
